module

public import OpenSwitch.Proofs.PositiveLift
/-! Critical generators obtained by projection or by adjoining a neutral line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem abscissa_zero_of [NeZero d] {A : Mat d} (hz : 0 ∈ eig A)
    (h : ∀ z ∈ eig A, z.re ≤ 0) : abscissa A = 0 := by
  obtain ⟨z,he,ha⟩ := (abscissa_max A).1
  exact le_antisymm (ha ▸ h z he) (eig_le_abscissa hz)

theorem eig_translate {A : Mat d} {a : ℝ} {z : ℂ} :
    z ∈ eig (A - a • 1) ↔ z + (a:ℂ) ∈ eig A := by
  simp only [eig_iff,map_sub,complexify_smul,map_one,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,sub_eq_iff_eq_add,add_smul]

theorem idempotent_critical [NeZero d] {A : Mat d} (h : A*A = A) (hn : A ≠ 0) :
    abscissa (A-1) = 0 := by
  have hi : complexify A * complexify A = complexify A := by rw [← map_mul,h]
  have he (z : ℂ) : z ∈ eig (A-1) ↔ z+1 ∈ eig A := by
    simpa using (eig_translate (A := A) (a := 1) (z := z))
  apply abscissa_zero_of
  · rw [he,zero_add,eig_iff]
    have hm : (complexify A).mulVec ≠ (0 : CMat d).mulVec :=
      fun e => hn (complexify_inj ((Matrix.mulVec_injective e).trans (map_zero _).symm))
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hm
    rw [Matrix.zero_mulVec] at hx
    exact ⟨_,hx,by rw [Matrix.mulVec_mulVec,hi,one_smul]⟩
  · intro z hz
    obtain ⟨x,hx,hx'⟩ := eig_iff.mp ((he z).mp hz)
    have hh : ((z+1)*(z+1)) • x = (z+1) • x := by
      calc
        _ = (complexify A).mulVec ((complexify A).mulVec x) := by
          rw [hx',Matrix.mulVec_smul,hx',mul_smul]
        _ = _ := by rw [Matrix.mulVec_mulVec,hi,hx']
    have ht : (z+1)*z = 0 := by
      have h' := smul_left_injective _ hx hh
      linear_combination h'
    rcases mul_eq_zero.mp ht with h|h
    · have := congrArg Complex.re h
      simp at this; linarith
    · simp [h]

theorem back_critical [NeZero d] {f u : Vec d} (h : gain f 1 u = 1) :
    abscissa (back 1 u f) = 0 := by
  rw [back,one_smul]
  apply idempotent_critical (outer_idem h)
  intro he
  have hu : (outer u f).mulVec u = u := by rw [outer_mul,← gain_one,h,one_smul]
  rw [he,Matrix.zero_mulVec] at hu
  simp [← hu] at h

namespace Lift

theorem complex_aux (a : ℝ) (A : Mat d) :
    complexify (auxiliary a A) = auxiliary (a:ℂ) (complexify A) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [complexify,Matrix.one_apply,apply_ite Complex.ofReal]

theorem aux_bound {a : ℝ} {A : Mat d} (he : ∀ z ∈ eig A, z.re ≤ a) :
    abscissa (auxiliary a A) = 0 := by
  apply abscissa_zero_of
  · rw [eig_iff,complex_aux]
    refine ⟨Fin.cons (1 : ℂ) (0 : CVec d),fun h => by simpa using congrFun h 0,?_⟩
    rw [aux_act,Matrix.mulVec_zero,zero_smul]; ext i
    cases i using Fin.cases <;> simp
  · intro z hz
    by_cases h : z = 0
    · simp [h]
    obtain ⟨x,hx,hx'⟩ := eig_iff.mp hz
    rw [complex_aux,← Fin.cons_self_tail x,aux_act] at hx'
    have hx0 : x 0 = 0 := (mul_eq_zero.mp
      (show z * x 0 = 0 by simpa using (congrFun hx' 0).symm)).resolve_left h
    have hv : z ∈ eig (A - a • 1) := by
      rw [eig_iff,map_sub,complexify_smul,map_one]
      refine ⟨Fin.tail x,?_,?_⟩
      · intro ht
        apply hx; ext i
        cases i using Fin.cases with
        | zero => exact hx0
        | succ j => exact congrFun ht j
      · ext i : 1
        simpa [Fin.tail] using congrFun hx' i.succ
    have hr := he _ (eig_translate.mp hv)
    rw [Complex.add_re,Complex.ofReal_re] at hr
    linarith

theorem aux_critical {a : ℝ} {A : Mat d} (ha : 0 ≤ a) (he : ∀ z ∈ eig A, z.re = 0) :
    abscissa (auxiliary a A) = 0 :=
  aux_bound fun z hz => (he z hz).le.trans ha

end Lift
end OpenLoop
end
