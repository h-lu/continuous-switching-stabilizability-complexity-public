module

public import OpenSwitch.Proofs.SineGrid
/-! The characteristic polynomial along the entire closed segment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem eig_iff_det {B : Mat d} {z : ℂ} :
    z ∈ eig B ↔ (z • (1:CMat d) - complexify B).det = 0 := by
  rw [eig_def,spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
    Algebra.algebraMap_eq_smul_one,not_not]

namespace Sine

def poly {K : Type} [Field K] (p z : K) :=
  z * ((z + 4 - 3*p)^2 + (1-p)^2 - p*(1-p)/16) - p^2 * (1-p)/16

theorem detFormula (p : ℝ) (z : ℂ) :
    z ∈ eig ((1-p) • sinePair 0 + p • sinePair 1) ↔ poly (p:ℂ) z = 0 := by
  have he : (1-p) • sinePair 0 + p • sinePair 1 =
      Lift.S 2 * ((1-p) • D + p • C) * Lift.T 2 := by
    rw [conjugate 0,conjugate 1,mul_add,add_mul,mul_smul_comm,mul_smul_comm,
      smul_mul_assoc,smul_mul_assoc]; rfl
  rw [he,(Lift.pair _).spectrum_eq,eig_iff_det]
  apply eq_iff_eq_cancel_right.mpr
  rw [Matrix.det_fin_three,D,C,C_rat]
  simp only [map_add,complexify_smul]
  norm_num [poly,Matrix.one_apply,show ∀ B : Mat 3, ∀ i j, complexify B i j = (B i j:ℂ) from
    fun _ _ _ => rfl,realMat,sineD]
  ring

theorem positive_root (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ r : ℝ, 0 < r ∧ (r:ℂ) ∈ eig ((1-p) • sinePair 0 + p • sinePair 1) := by
  have hl : poly p 0 < 0 := by
    rw [poly,zero_mul,zero_sub]
    have h : 0 < 1-p := by linarith
    exact neg_lt_zero.mpr (by positivity)
  have hr : 0 < poly p 1 := by
    have h₁ : p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (p-1)]
    have h₂ : p^2*(1-p) ≤ 1 := by
      exact (mul_le_of_le_one_left (by linarith) (pow_le_one₀ hp.le hp'.le)).trans (by linarith)
    have h₃ : (2:ℝ)^2 ≤ (1+4-3*p)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    rw [poly]
    linarith only [h₁,h₂,h₃,sq_nonneg (1-p)]
  have hc : Continuous (poly p) := by unfold poly; fun_prop
  obtain ⟨r,hr',he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Icc (poly p 0) (poly p 1) from ⟨hl.le,hr.le⟩)
  refine ⟨r,lt_of_le_of_ne hr'.1 (fun h => hl.ne (h.symm ▸ he)),?_⟩
  rw [detFormula]
  unfold poly at he ⊢
  exact_mod_cast he


theorem left_spec (z : ℂ) :
    z ∈ eig (sinePair 0) ↔ z = 0 ∨ z = -4 + Complex.I ∨ z = -4 - Complex.I := by
  have he := detFormula 0 z
  simp only [sub_zero,one_smul,zero_smul,add_zero,Complex.ofReal_zero] at he
  have hf : poly 0 z = z*((z-(-4+Complex.I))*(z-(-4-Complex.I))) := by
    have h : (z-(-4+Complex.I))*(z-(-4-Complex.I)) = (z+4)^2-Complex.I^2 := by ring
    rw [h,Complex.I_sq,poly]; ring
  rw [he,hf,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem right_spec (z : ℂ) : z ∈ eig (sinePair 1) ↔ z = 0 ∨ z = -1 := by
  have he := detFormula 1 z
  simp only [sub_self,one_smul,zero_smul,zero_add,Complex.ofReal_one] at he
  rw [he,show poly 1 z = z*(z-(-1))^2 by rw [poly]; ring,mul_eq_zero,pow_eq_zero_iff
    (by decide : (2:ℕ) ≠ 0),sub_eq_zero]

theorem critical : CriticalMetzler sinePair := by
  intro i
  refine ⟨strict i,?_⟩
  have h : IsGreatest (Complex.re '' eig (sinePair i)) 0 := by
    constructor
    · refine ⟨0,?_,rfl⟩
      fin_cases i
      · exact (left_spec 0).mpr (Or.inl rfl)
      · exact (right_spec 0).mpr (Or.inl rfl)
    · rintro _ ⟨z,hz,rfl⟩
      fin_cases i
      · rcases (left_spec z).mp hz with rfl|rfl|rfl <;> norm_num
      · rcases (right_spec z).mp hz with rfl|rfl <;> norm_num
  exact h.csSup_eq

theorem no_static : ¬ Static sinePair := by
  rintro ⟨B,⟨p,hp,rfl⟩,hh⟩
  have he : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have hmix : mix sinePair p = (1-p 1) • sinePair 0 + p 1 • sinePair 1 := by
    rw [mix,Fin.sum_univ_two,show 1 - p 1 = p 0 by linarith]
  rw [hmix] at hh
  rcases (hp.1 1).eq_or_lt with h|h
  · rw [← h,sub_zero,one_smul,zero_smul,add_zero,hurwitz_iff,(critical 0).2] at hh
    exact lt_irrefl _ hh
  rcases (show p 1 ≤ 1 by linarith [hp.1 0]).eq_or_lt with h'|h'
  · rw [h',sub_self,zero_smul,one_smul,zero_add,hurwitz_iff,(critical 1).2] at hh
    exact lt_irrefl _ hh
  obtain ⟨r,hr,hz⟩ := positive_root _ h h'
  exact hr.not_ge (hh _ hz).le

end Sine
end OpenLoop
end
