module

public import OpenSwitch.Proofs.PlaneBasis
public import OpenSwitch.Proofs.ACLine
public import OpenSwitch.Proofs.Arrows
/-! Liouville's formula in dimension two, and triangular flows. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Plane

variable {L : Family m 2} {A B : Mat 2} {x y : Vec 2} {t s : ℝ}

theorem flow_entry (A : Mat 2) (i j : Fin 2) (s t : ℝ) :
    ACLine s t (fun r => flow A r i j) (fun r => (A * flow A r) i j) := by
  exact ACLine.project (flow_contDiff A).contDiffOn.absolutelyContinuousOnInterval
    (.of_forall (flow_deriv A)) (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

theorem det_flow (A : Mat 2) (ht : 0 ≤ t) :
    (flow A t).det = Real.exp (A.trace * t) := by
  let h := flow_entry A
  have hd := ((h 0 0 0 t).mul (h 1 1 0 t)).sub ((h 0 1 0 t).mul (h 1 0 0 t))
  have he := hd.exact_growth ht A.trace (by
    intro r _
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace_fin_two]
    ring)
  simpa [Matrix.det_fin_two] using he

theorem det_ge {w : Word 2} (hw : Legal L .listed .free w) {r : ℝ}
    (hr : ∀ i, r ≤ (L i).trace) : Real.exp (r * elapsed w) ≤ (endpoint w).det := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨⟨ht,i,hi⟩,hw⟩ := legal_cons.mp hw
    rw [endpoint_cons,Matrix.det_mul,hi,det_flow _ ht.1.le,elapsed_cons,mul_add,Real.exp_add,mul_comm]
    exact mul_le_mul (ih hw) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (hr i) ht.1.le)) (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans (ih hw))

theorem tri_lower (A : Mat 2) (h : A 1 0 = 0) (ht : 0 ≤ t) (j : Fin 2) :
    flow A t 1 j = Real.exp (A 1 1 * t) * (1 : Mat 2) 1 j := by
  simpa using (flow_entry A 1 j 0 t).exact_growth ht (A 1 1)
    (fun r _ => by simp [Matrix.mul_apply,Fin.sum_univ_two,h])

theorem tri_flow (A : Mat 2) (h : A 1 0 = 0) (ht : 0 ≤ t) :
    flow A t 1 0 = 0 ∧ ∀ i : Fin 2, flow A t i i = Real.exp (A i i * t) := by
  refine ⟨by simpa using tri_lower _ h ht 0,?_⟩
  intro i
  fin_cases i
  · simpa using (flow_entry A 0 0 0 t).exact_growth ht (A 0 0) (fun r hr => by
      simp [Matrix.mul_apply,Fin.sum_univ_two,tri_lower A h hr.1])
  · simpa using tri_lower _ h ht 1

theorem tri_upper (A : Mat 2) (h : A 0 1 = 0) (ht : 0 ≤ t) : flow A t 0 1 = 0 := by
  simpa using (flow_entry A 0 1 0 t).exact_growth ht (A 0 0)
    (fun r _ => by simp [Matrix.mul_apply,Fin.sum_univ_two,h])

theorem length_sq (x : Vec 2) : length₂ x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [length₂,Real.sq_sqrt (by positivity),Fin.sum_univ_two]

theorem col_sq (A : Mat 2) (j : Fin 2) :
    A 0 j ^ 2 + A 1 j ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := length_mulVec_le A (unit j)
  rw [unit_length,mul_one] at h
  have he := pow_le_pow_left₀ (length_nonneg _) h 2
  rw [length_sq] at he
  simpa [mul_unit] using he

theorem det_le (A : Mat 2) : A.det ≤ ‖A‖ ^ 2 := by
  rw [Matrix.det_fin_two]
  nlinarith only [col_sq A 0,col_sq A 1,sq_nonneg (A 0 0 - A 1 1),sq_nonneg (A 1 0 + A 0 1)]

theorem trace_lower (hm : 0 < m) (L : Family m 2) {r : ℝ} (hr : ∀ i, r ≤ (L i).trace / 2) :
    r ≤ optimal L .listed .free := by
  apply (norm_glb hm L .listed (c := .free) trivial).2
  rintro _ ⟨w,hw,ht,rfl⟩
  have hd := (det_ge hw (r := 2*r) (fun i => by linarith [hr i])).trans (det_le _)
  have he := Real.log_le_log (Real.exp_pos _) hd
  rw [Real.log_exp,Real.log_pow] at he
  rw [le_div_iff₀ ht]
  norm_num at he
  linarith

end Plane
end OpenLoop
end
