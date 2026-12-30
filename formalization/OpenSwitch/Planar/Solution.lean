module

public import OpenSwitch.Planar.Statement
public import OpenSwitch.Proofs.PlaneTime

/-!
# One and two dimensions

The statements are copied from the corresponding frozen Challenge.
See the proof inventory for coverage.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

/-- The scalar observation preceding Proposition 6.1. -/
theorem scalar_formula :
  ∀ (m : ℕ), 0 < m → ∀ (L : Family m 1) u,
    IsLeast (Set.range (fun i => L i 0 0)) (optimal L u .free) := by
  intro m hm L u
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => L i 0 0)
    Finset.univ_nonempty
  have he (j : Fin m) (s : ℝ) : flow (L j) s = Real.exp (L j 0 0 * s) • (1 : Mat 1) := by
    have h : L j = L j 0 0 • (1 : Mat 1) := by
      ext x y
      rw [Fin.eq_zero x,Fin.eq_zero y]
      simp
    exact (congrArg (fun B => flow B s) h).trans (flow_scalar _ _)
  have hlow (w : Word 1) (hw : Legal L .listed .free w) :
      Real.exp (L i 0 0 * elapsed w) ≤ ‖endpoint w‖ := by
    induction w with
    | nil => simp
    | cons a w ih =>
      obtain ⟨⟨ht,j,hj⟩,h⟩ := legal_cons.mp hw
      rw [elapsed_cons,endpoint_cons,hj,he,mul_smul_comm,mul_one,norm_smul,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),mul_add,Real.exp_add]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (hi j (Finset.mem_univ _)) ht.1.le)) (ih h) (Real.exp_pos _).le (Real.exp_pos _).le
  have hv : optimal L .listed .free = L i 0 0 := by
    apply le_antisymm
    · have hw : Legal L .listed .free [(1,L i)] :=
        legal_cons.mpr ⟨⟨⟨zero_lt_one,trivial⟩,i,rfl⟩,legal_nil⟩
      simpa [he, norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
        hw.optimal_le_norm hm (by simp)
    · apply (norm_glb hm L .listed (c := .free) trivial).2
      rintro _ ⟨w,hw,ht,rfl⟩
      exact (le_div_iff₀ ht).mpr ((Real.le_log_iff_exp_le (endpoint_norm_pos w)).mpr (hlow w hw))
  rw [free_optimal hm L u .listed,hv]
  exact ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j (Finset.mem_univ _)⟩

/-- Proposition 6.1, both branches of the exact real formula. CanTurn requires one
common orientation and allows a different witness mode at each nonzero vector. -/
theorem planar_formula :
  ∀ (m : ℕ), 0 < m → ∀ (L : Family m 2) u,
    IsLeast (planarCandidates L) (optimal L u .free) := by
  intro m hm L u
  exact Plane.least hm L u

/-- Proposition 6.1, the strict bit-model decision for arbitrary rational planar lists.
One machine must handle all lengths and all entry sizes. -/
theorem planar_polynomial :
  ∀ u, InP (restricted (fun _ d _ => d = 2) (switching u .free)) := by
  exact Timed.plane_poly

end OpenLoop
end
