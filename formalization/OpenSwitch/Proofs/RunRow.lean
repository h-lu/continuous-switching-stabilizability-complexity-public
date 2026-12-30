module

public import OpenSwitch.Proofs.Choices
public import OpenSwitch.Proofs.TestTiles

/-!
Encode a bounded window of a machine state as a row and compute its successors for a bounded
run.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Turing TM2
namespace Tableau
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
variable {M : FinTM2}

variable [∀ k, Finite (M.Γ k)]
  {ι : Type} {c : ι → Bits} {s : ι → Bits} {n j t : ι → ℕ} {x : ι → State M}

def ribbon (M : FinTM2) [∀ k, Finite (M.Γ k)] (x : State M) (n : ℕ) :=
  List.ofFn fun j : Fin n => index (snap x j.val)

def Row (c : ι → Bits) (M : FinTM2) [∀ k, Finite (M.Γ k)] (x : ι → State M) (n : ι → ℕ) :=
  Works c fun i => ribbon M (x i) (n i)

theorem Row.get (h : Row c M x n) (hj : Works c j) (hl : ∀ i, j i < n i) :
    Choices c fun i => snap (x i) (j i) := by
  have hh : Works c fun i => ribbon M (x i) (n i) := h
  refine Choices.ofIdx ((hh.getD hj (Works.const 0)).eq ?_)
  intro i
  exact getD_ofFn (fun k : Fin (n i) => index (snap (x i) k.val)) ⟨j i,hl i⟩ _

theorem Row.at (h : Row c M x n) (hj : Works c j) (hn : Works c n)
    (hp : ∀ i, 0 < n i) (hx : ∀ i k, ((x i).stk k).length ≤ n i) :
    Choices c fun i => read (x i).stk (j i) := by
  intro a
  refine (hj.lt hn).split ?_ ?_
  · have ht : Row (fun z : {i // j i < n i} => c z) M (fun z => x z) (fun z => n z) :=
      Works.sub h Subtype.val
    exact (ht.get (hj.sub Subtype.val) fun i => i.2).map Prod.snd a
  · refine (Tests.const (blank M = a)).iff fun i => ?_
    dsimp only
    rw [read_blank (x := x i) (hp i) (le_of_not_gt i.2) (hx i)]

theorem Row.advance (h : Row c M x n) (hn : Works c n) (hp : ∀ i, 0 < n i)
    (hx : ∀ i k, ((x i).stk k).length ≤ n i) :
    Row c M (fun i => Tableau.advance M (x i)) n := by
  unfold Row ribbon
  refine hn.ofFn ?_
  intro d hd hj
  have hv : Row d M (fun i => x i.1) (fun i => n i.1) := Works.along h Sigma.fst hd
  have hm := hn.along Sigma.fst hd
  have hc := (hv.get hj (fun i => i.2.isLt)).map Prod.fst
  have hw : Choices d (fun i => window M (x i.1) i.2.val) := by
    refine hc.pair (Choices.pair ?_ ?_)
    · exact Choices.pi (fun w => hv.at (Works.const _) hm (fun i => hp _) (fun i => hx _))
    · exact Choices.pi (fun w => hv.at (offsetTime hj w) hm (fun i => hp _) (fun i => hx _))
  exact (hw.map (nextCell M)).idx.eq fun i => by rw [next_window]

theorem Row.start (e : M.Γ M.k₀ ≃ Bool) (hs : Works c s) (hn : Works c n) :
    Row c M (fun i => beginAt M e (s i)) n := by
  unfold Row ribbon
  refine hn.ofFn ?_
  intro d hd hj
  have hb : Choices d (fun i => (s i.1)[i.2.val]?) :=
    fun a => ((hs.along Sigma.fst hd).optionBit hj a).iff fun _ => eq_comm
  have h0 : Choices d (fun i => decide (i.2.val = 0)) :=
    Choices.ofBool (hj.isZero.iff fun _ => by simp)
  refine ((h0.pair hb).map (fun v => initial M e (if v.1 then 0 else 1) v.2)).idx.eq fun i => ?_
  rw [← initial_eq]
  by_cases hi : i.2.val = 0 <;> simp [initial,hi]

theorem Row.run (e : M.Γ M.k₀ ≃ Bool) (hs : Works c s) (ht : Works c t)
    (hn : Works c n) (hp : ∀ i, 0 < n i)
    (hl : ∀ i, (s i).length + t i*reach M ≤ n i) :
    Row c M (fun i => ticks M (beginAt M e (s i)) (t i)) n := by
  let a i j := ticks M (beginAt M e (s i)) j
  let u i j := ribbon M (a i j) (n i)
  have hsz := hn.bound.mul (Small.const (2*Nat.card (Cell M)+1))
  refine Works.iterate u ht (Row.start e hs hn) hsz ?_ ?_
  · intro i j _
    refine (wt_bound (l := u i j) (m := Nat.card (Cell M)) ?_).trans ?_
    · intro x hx
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hx
      rw [wt_nat]; exact (idx_lt _).le
    · simp [u,ribbon]
  · intro d hd _ ha
    have hh : Row d M (fun z => a z.1 z.2.val) (fun z => n z.1) := ha
    have hx (z : Stage t) (k : M.K) : ((a z.1 z.2.val).stk k).length ≤ n z.1 :=
      (ticks_length _ _ _).trans ((Nat.add_le_add (start_length ..)
        (Nat.mul_le_mul_right _ z.2.isLt.le)).trans (hl _))
    refine Works.eq (hh.advance (hn.along Sigma.fst hd) (fun _ => hp _) hx) ?_
    intro z
    unfold u a
    rw [ticks_succ]
end Tableau

end OpenLoop.Timed
end
