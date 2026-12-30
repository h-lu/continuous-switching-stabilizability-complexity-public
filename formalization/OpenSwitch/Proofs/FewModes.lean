module

public import OpenSwitch.Proofs.MixEvaluation
public import OpenSwitch.Proofs.Averages
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
Apply Carathéodory in matrix space and pad a representation to exactly d² + 1 entries.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Decision
open Timed


theorem hull_iff (L : Family m d) (A : Mat d) : InHull L A ↔ A ∈ convexHull ℝ (range L) := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (convex_convexHull ℝ (range L)).sum_mem (fun i _ => hp.1 i) hp.2
      fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩
  · intro h
    exact convexHull_min (by rintro _ ⟨i,rfl⟩; exact allowed_index L .hull i) (convex_hull L) h

def modeBound (d : ℕ) := d*d+1

theorem cover_modes (hm : 0 < m) (L : Family m d) {s : Finset (Mat d)}
    (hs : (s : Set (Mat d)) ⊆ range L) (hi : AffineIndependent ℝ ((↑) : s → Mat d)) :
    ∃ r : Fin (modeBound d) → Fin m, (s : Set (Mat d)) ⊆ range (L ∘ r) := by
  have hb : Fintype.card s ≤ Module.finrank ℝ (Mat d) + 1 :=
    hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  have hc : Fintype.card s ≤ Fintype.card (Fin (modeBound d)) := by
    rw [Fintype.card_fin]
    simpa only [modeBound,Mat,Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin]
      using hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  choose g hg using (show ∀ x : s, ∃ j, L j = x.val from fun x => hs x.2)
  let r := Function.extend e g (fun _ => ⟨0,hm⟩)
  refine ⟨r,fun x hx => ⟨e ⟨x,hx⟩,?_⟩⟩
  rw [Function.comp_apply,show r (e ⟨x,hx⟩) = g ⟨x,hx⟩ from e.injective.extend_apply ..]
  exact hg _

theorem few_modes (hm : 0 < m) (L : Family m d) :
    Static L ↔ ∃ r : Fin (modeBound d) → Fin m, Static (L ∘ r) := by
  constructor
  · rintro ⟨A,hA,hh⟩
    rw [hull_iff,convexHull_eq_union] at hA
    simp only [Set.mem_iUnion,exists_prop] at hA
    obtain ⟨s,hs,hi,he⟩ := hA
    obtain ⟨r,hr⟩ := cover_modes hm L hs hi
    exact ⟨r,A,(hull_iff _ _).mpr (convexHull_mono hr he),hh⟩
  · rintro ⟨r,A,hA,hh⟩
    exact ⟨A,(hull_iff L A).mpr (convexHull_mono (range_comp_subset_range _ _)
      ((hull_iff _ _).mp hA)),hh⟩

end Decision
end OpenLoop
end
