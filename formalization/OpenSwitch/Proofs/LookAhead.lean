module

public import Statement
public import Mathlib.Data.Set.Finite.List

/-!
Bound the depth of stack data inspected by one instruction and express its action on a finite
window.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Turing TM2

namespace Tableau
variable {K Λ σ : Type} [DecidableEq K] {G : K → Type}

abbrev Tape (G : K → Type) := (k : K) → List (G k)
abbrev Symbol (G : K → Type) := Bool × ((k : K) → Option (G k))

def read (s : Tape G) (j : ℕ) : Symbol G :=
  (decide (j = 0),fun k => (s k)[j]?)

def offset (j : ℕ) : Bits → ℕ
  | [] => j
  | false::l => offset j l - 1
  | true::l => offset j l + 1

def Near (r : ℕ) (s : Tape G) (j : ℕ) (t : Tape G) (l : ℕ) : Prop :=
  ∀ w : Bits, w.length ≤ r → read s (offset j w) = read t (offset l w)

namespace Near
variable {r u j l : ℕ} {s t : Tape G}
omit [DecidableEq K] in
theorem mono (h : Near r s j t l) (h₁ : u ≤ r) : Near u s j t l :=
  fun w hw => h w (hw.trans h₁)
omit [DecidableEq K] in
theorem here (h : Near r s j t l) : read s j = read t l := h [] (Nat.zero_le _)
omit [DecidableEq K] in
theorem peek (h : Near r s 0 t 0) (k : K) : (s k).head? = (t k).head? := by
  have he := congrFun (congrArg Prod.snd h.here) k
  simp only [read] at he
  cases h₁ : s k <;> cases h₂ : t k <;> simp [h₁,h₂] at he ⊢
  assumption

theorem push (h : Near (r+1) s j t l) (k : K) (b : G k) :
    Near r (Function.update s k (b :: s k)) j (Function.update t k (b :: t k)) l := by
  intro w hw
  have hu := h w (by omega)
  have hp := h (false::w) (by simpa)
  have hz := congrArg Prod.fst hu
  refine Prod.ext hz (funext fun a => ?_)
  simp only [read]
  by_cases he : a = k
  · subst a
    simp only [Function.update_self]
    have hb := congrFun (congrArg Prod.snd hp) k
    simp only [read,offset] at hb
    simp only [read,decide_eq_decide] at hz
    cases h1 : offset j w <;> cases h2 : offset l w <;> simp_all
  · simp only [Function.update_of_ne he]
    exact congrFun (congrArg Prod.snd hu) a

theorem pop (h : Near (r+1) s j t l) (k : K) :
    Near r (Function.update s k (s k).tail) j (Function.update t k (t k).tail) l := by
  intro w hw
  have hu := h w (by omega)
  have hp := h (true::w) (by simpa)
  have hz := congrArg Prod.fst hu
  refine Prod.ext hz (funext fun a => ?_)
  simp only [read]
  by_cases he : a = k
  · subst a
    simp only [Function.update_self,List.getElem?_tail]
    exact congrFun (congrArg Prod.snd hp) k
  · simp only [Function.update_of_ne he]
    exact congrFun (congrArg Prod.snd hu) a
end Near

def depth : Stmt G Λ σ → ℕ
  | .push _ _ p | .pop _ _ p => depth p + 1
  | .peek _ _ p | .load _ p => depth p
  | .branch _ p q => max (depth p) (depth q)
  | .goto _ | .halt => 0

abbrev Snapshot (G : K → Type) (Λ σ : Type) := (Option Λ × σ) × Symbol G
def snap (x : Cfg G Λ σ) (j : ℕ) : Snapshot G Λ σ := ((x.l,x.var),read x.stk j)

theorem localStep (p : Stmt G Λ σ) (x : σ) {s t : Tape G} {j l : ℕ}
    (hz : Near (depth p) s 0 t 0) (hj : Near (depth p) s j t l) :
    snap (stepAux p x s) j = snap (stepAux p x t) l := by
  induction p generalizing s t x with
  | push k f p ih => exact ih _ (hz.push _ _) (hj.push _ _)
  | pop k f p ih =>
    simp only [stepAux,hz.peek k]
    exact ih _ (hz.pop k) (hj.pop k)
  | peek k f p ih =>
    simp only [stepAux,hz.peek k]
    exact ih _ hz hj
  | load f p ih => exact ih _ hz hj
  | branch f p q ip iq =>
    simp only [stepAux]
    cases f x with
    | false => exact iq _ (hz.mono (le_max_right ..)) (hj.mono (le_max_right ..))
    | true => exact ip _ (hz.mono (le_max_left ..)) (hj.mono (le_max_left ..))
  | goto => exact Prod.ext rfl hj.here
  | halt => exact Prod.ext rfl hj.here

theorem stepLength (p : Stmt G Λ σ) (x : σ) (s : Tape G) (a : K) :
    ((stepAux p x s).stk a).length ≤ (s a).length + depth p := by
  induction p generalizing s x with
  | push k f p ih =>
    refine (ih _ _).trans ?_
    by_cases he : a = k
    · subst a; simp [depth]; omega
    · simp [depth,Function.update_of_ne he]
  | pop k f p ih =>
    refine (ih _ _).trans ?_
    by_cases he : a = k
    · subst a; simp [depth]; omega
    · simp [depth,Function.update_of_ne he]
  | peek k f p ih => exact ih _ _
  | load f p ih => exact ih _ _
  | branch f p q ip iq =>
    simp only [stepAux,depth]
    cases f x with
    | false => exact (iq _ _).trans (Nat.add_le_add_left (le_max_right ..) _)
    | true => exact (ip _ _).trans (Nat.add_le_add_left (le_max_left ..) _)
  | goto => exact le_refl _
  | halt => exact le_refl _

end Tableau

end OpenLoop.Timed
end
