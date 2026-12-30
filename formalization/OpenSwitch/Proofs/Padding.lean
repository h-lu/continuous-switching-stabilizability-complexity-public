module

public import OpenSwitch.Proofs.MachineTicks

/-!
Recover a finite certificate from padded bits and verify the initial tape and blank tail.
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

theorem padded {n : ℕ} (f : ℕ → Option Bool)
    (h : ∀ j, n ≤ j → f j = none)
    (g : ∀ j k, j < k → f j = none → f k = none) :
    ∃ w : Bits, w.length ≤ n ∧ ∀ j, w[j]? = f j := by
  induction n generalizing f with
  | zero => exact ⟨[],le_rfl,fun j => (h j (Nat.zero_le _)).symm⟩
  | succ n ih =>
    cases e : f 0 with
    | none =>
      refine ⟨[],Nat.zero_le _,?_⟩
      rintro (_|j)
      · exact e.symm
      · exact (g 0 _ (Nat.succ_pos _) e).symm
    | some b =>
      obtain ⟨w,hw,hf⟩ := ih (fun j => f (j+1))
        (fun _ hj => h _ (Nat.succ_le_succ hj))
        (fun _ _ hj => g _ _ (Nat.succ_lt_succ hj))
      refine ⟨b::w,Nat.succ_le_succ hw,?_⟩
      rintro (_|j)
      · exact e.symm
      · exact hf j

theorem padded_prefix (s : Bits) (b : ℕ) (f : ℕ → Option Bool)
    (h : ∀ j, s.length+b ≤ j → f j = none)
    (g : ∀ j k, j < k → f j = none → f k = none)
    (p : ∀ j, j < s.length → f j = s[j]?) :
    ∃ w : Bits, w.length ≤ b ∧ ∀ j, (s++w)[j]? = f j := by
  obtain ⟨w,hw,hf⟩ := padded (n := b) (fun j => f (s.length+j))
    (fun j hj => h _ (Nat.add_le_add_left hj _)) (fun _ _ hk => g _ _ (by omega))
  refine ⟨w,hw,fun j => ?_⟩
  by_cases hj : j < s.length
  · rw [List.getElem?_append_left hj,p j hj]
  rw [List.getElem?_append_right (le_of_not_gt hj),hf,Nat.add_sub_of_le (le_of_not_gt hj)]

def initial (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (j : ℕ) (b : Option Bool) : Cell M :=
  ((some M.main,M.initialState),decide (j = 0),fun k =>
    if h : k = M.k₀ then h.symm ▸ b.map e.invFun else none)

theorem initial_eq (e : M.Γ M.k₀ ≃ Bool) (j : ℕ) (s : Bits) :
    initial M e j s[j]? = snap (beginAt M e s) j := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k
  by_cases h : k = M.k₀
  · subst k
    simp [initial,snap,read,beginAt,initList]
  · simp [initial,snap,read,beginAt,initList,h]

theorem last_bit (e : M.Γ M.k₁ ≃ Bool) (b : Bool) (j : ℕ) :
    (snap (endAt M e [b]) j).2 = if j = 0 then (snap (endAt M e [b]) 0).2
      else (false,fun _ => none) := by
  by_cases hj : j = 0
  · simp [hj]
  · simp only [snap,read,hj,decide_false,ite_false]
    congr 1
    funext k
    by_cases h : k = M.k₁
    · subst k
      rw [end_stack,List.getElem?_eq_none (by simp; omega)]
    · simp [endAt,haltList,h]

theorem last_inj (e : M.Γ M.k₁ ≃ Bool) {b c : Bool}
    (he : snap (endAt M e [b]) 0 = snap (endAt M e [c]) 0) : b = c := by
  have h := congrFun (congrArg Prod.snd (congrArg Prod.snd he)) M.k₁
  simp only [snap,read,end_stack,List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at h
  exact e.symm.injective h

def blank (M : FinTM2) : Symbol M.Γ := (false,fun _ => none)
theorem read_blank {x : State M} {w j : ℕ} (hw : 0 < w) (hj : w ≤ j)
    (hx : ∀ k, (x.stk k).length ≤ w) : read x.stk j = blank M := by
  apply Prod.ext
  · change decide (j = 0) = false
    simp [show j ≠ 0 by omega]
  · exact funext fun k => List.getElem?_eq_none ((hx k).trans hj)

end Tableau

end OpenLoop.Timed
end
