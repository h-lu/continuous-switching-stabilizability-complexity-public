module

public import OpenSwitch.Proofs.PrimeRegisters
/-! The finite control of prime multiplication, exact division, and restoration. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Counter
variable {k : ℕ}

def cap (k : ℕ) := Finset.univ.sup (primeAt (k := k))
abbrev Pending (k : ℕ) := Fin (cap k + 1)
def clip (l n : ℕ) : Fin (l+1) := ⟨min n l,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem prime_le (i : Fin k) : primeAt i ≤ cap k :=
  Finset.le_sup (Finset.mem_univ i)

theorem one_le (i : Fin k) : 1 ≤ cap k := (prime i).pos.trans_le (prime_le i)

@[simp] theorem clip_val {l n : ℕ} (h : n ≤ l) : (clip l n).val = n := min_eq_left h
@[simp] theorem clip_end {l n : ℕ} (h : l ≤ n) : clip l n = Fin.last l :=
  Fin.ext (min_eq_right h)

inductive Node (k l : ℕ)
  | main (pc : Fin (l+1))
  | mult (i : Fin k) (pc : Fin (l+1)) (n : Pending k)
  | divide (i : Fin k) (pos zero : Fin (l+1)) (n : Pending k)
  | restore (i : Fin k) (plain : Bool) (pc : Fin (l+1)) (n : Pending k)
  deriving Fintype

variable {l : ℕ}
abbrev size (k l : ℕ) := Fintype.card (Node k l)
def mark (q : Node k l) : Fin (size k l) := Fintype.equivFin _ q
def cfg (q : Node k l) (a b : ℕ) : Fin (size k l) × Store := (mark q,![a,b])

open Hilbert10.RegisterMachine (Instr)

def dispatch (l : ℕ) : Instr k → Node k l
  | .inc i p => .mult i (clip l p) 0
  | .dec i p z => .divide i (clip l p) (clip l z) 0

def factor (i : Fin k) (plain : Bool) := if plain then 1 else primeAt i

def codeFor (P : List (Instr k)) : Node k P.length → CounterOp (size k P.length)
  | .main p =>
    match P[p.val]? with
    | none => .stop
    | some o => .test 1 (mark (dispatch P.length o)) (mark (dispatch P.length o))
  | .mult i p n =>
    if n.val = 0 then .test 0 (mark (.restore i true p 0))
      (mark (.mult i p (clip (cap k) (primeAt i))))
    else .inc 1 (mark (.mult i p (clip (cap k) (n.val-1))))
  | .divide i p z n =>
    if n.val = primeAt i then .inc 1 (mark (.divide i p z 0))
    else .test 0
      (mark (if n.val = 0 then .restore i true p 0 else .restore i false z n))
      (mark (.divide i p z (clip (cap k) (n.val+1))))
  | .restore i b p n =>
    if n.val = 0 then .test 1 (mark (.main p))
      (mark (.restore i b p (clip (cap k) (factor i b))))
    else .inc 0 (mark (.restore i b p (clip (cap k) (n.val-1))))

def machine (P : List (Instr k)) : Machine (size k P.length) where
  initial := mark (.main 0)
  accept := mark (.main (Fin.last _))
  code q := codeFor P ((Fintype.equivFin _).symm q)

variable (P : List (Instr k))

@[simp] theorem code_mark (q : Node k P.length) : (machine P).code (mark q) = codeFor P q := by
  simp [machine,mark]

theorem stop : (machine P).code (machine P).accept = .stop := by
  change (machine P).code (mark (.main (Fin.last _))) = _
  rw [code_mark]
  simp [codeFor]

theorem tick_cfg (q : Node k P.length) (a b : ℕ) :
    tick (machine P) (cfg q a b) = execute (mark q) ![a,b] (codeFor P q) := by
  simp [tick,cfg]

@[simp] theorem update₀ (a b n : ℕ) : Function.update (![a,b] : Store) 0 n = ![n,b] := by
  ext i; fin_cases i <;> simp
@[simp] theorem update₁ (a b n : ℕ) : Function.update (![a,b] : Store) 1 n = ![a,n] := by
  ext i; fin_cases i <;> simp

def Runs (x y : Fin (size k P.length) × Store) : Prop := ∃ n, (tick (machine P))^[n] x = y

variable {P} {x y z : Fin (size k P.length) × Store}

theorem Runs.refl (P : List (Instr k)) (x) : Runs P x x := ⟨0,rfl⟩
theorem Runs.one (he : tick (machine P) x = y) : Runs P x y := ⟨1,he⟩

theorem Runs.trans (hx : Runs P x y) (hy : Runs P y z) : Runs P x z := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  exact ⟨m+n,by rw [Function.iterate_add_apply,hn,hm]⟩

theorem Runs.step (he : tick (machine P) x = y) (hy : Runs P y z) : Runs P x z :=
  (Runs.one he).trans hy

end Counter
end OpenLoop
end
