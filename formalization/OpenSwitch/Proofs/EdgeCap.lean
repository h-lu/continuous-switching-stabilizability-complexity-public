module

public import OpenSwitch.Proofs.AllPaths
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
Propagate upper bounds for slot operations and control the ratio of their scalar factors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace PolyCircuit
variable {D E : ℚ} {M N : RatMat 2} {X Y : Vec 3}

variable {h : ℕ} {P : Preset m n h} {A : Table m 2} {i j k : Fin n} {s : Fin h}

variable {H θ γ : ℝ} {v : Vec 2}

structure Cap (P : Preset m n h) (H : ℝ) : Prop where
  one : 1 ≤ H
  amp : P.E = 2*(P.G:ℚ)^2
  slot : ∀ s, (factor P s:ℝ)*(2*(slotBoost P s 0 0:ℝ)) ≤ H

def Condition (H : ℝ) (X : Vec 3) := X 0 ≤ H*leastValue X

theorem Condition.scale {r : ℝ} (h : Condition H X) (hr : 0 ≤ r) : Condition H (r • X) := by
  rw [Condition,least_smul hr,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h hr

theorem Condition.up {K : ℝ} (h : Condition H X) (hx : Lorentz X) (hk : H ≤ K) :
    Condition K X := h.trans (mul_le_mul_of_nonneg_right hk (lor_iff.mp hx))

theorem Cap.upper (hc : Cap P H) (s : Fin h) {v : Vec 2} {θ : ℝ}
    (he : realMat (slotBoost P s) = boost v θ) (ha : FixedData A P) :
    (factor P s:ℝ)*Real.exp θ ≤ H ∧ Real.exp θ ≤ H := by
  have h₀ : (slotBoost P s 0 0:ℝ) = Real.cosh θ := congrFun (congrFun he 0) 0
  have hf : 1 ≤ (factor P s:ℝ) := by exact_mod_cast factor_ge ha s
  have hh := hc.slot s
  rw [h₀,Real.cosh_eq] at hh
  have hl : (factor P s:ℝ)*Real.exp θ ≤ H := by
    linarith [mul_nonneg (zero_le_one.trans hf) (Real.exp_pos (-θ)).le]
  exact ⟨hl,(le_mul_of_one_le_left (Real.exp_pos _).le hf).trans hl⟩

theorem slot_amp (ha : FixedData A P) (hc : Cap P H)
    (hd : EdgeData (frame P (prev (P.vertex s))) (P.edge (P.vertex s))
      (slotBoost P s) (P.column (P.vertex s)) v θ γ) :
    let e := P.edge (P.vertex s)
    ((e.μ:ℝ)=e.a) ∨ ((e.μ:ℝ) = 2*e.a*Real.exp (-θ) ∧ 2 ≤ Real.exp θ) := by
  let i := P.vertex s
  have he (ha' : (P.edge i).amplifier = true) : Real.exp θ = (P.E:ℝ) := by
    obtain ⟨_,t,_,ht,hm,he,_⟩ := ha.2.2.2.2.2 s
    have h : Real.cosh θ = Real.cosh t := congrFun (congrFun (hd.mat.symm.trans hm) 0) 0
    rw [Real.cosh_strictMonoOn.injOn hd.positive.le ht.le h]
    exact he ha'
  have hg : 0 < (P.G:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ha.1)
  have h₁ (ha' : (P.edge i).amplifier = true) (h₂ : (P.edge i).a = P.G)
      (h₃ : (P.edge i).μ = (P.G:ℚ)⁻¹) :
      ((P.edge i).μ:ℝ) = 2*(P.edge i).a*Real.exp (-θ) ∧ 2 ≤ Real.exp θ := by
    rw [h₂,h₃,Real.exp_neg,he ha',hc.amp]; push_cast
    exact ⟨by field_simp, by nlinarith [show (1:ℝ) < P.G by exact_mod_cast ha.1]⟩
  rcases edge_compatible ha.2.2.2.1 (prev_next i) with ⟨_,_,h₂,h₃⟩|⟨_,hh⟩|⟨_,hh⟩
  · exact .inl (congrArg Rat.cast (h₃.trans h₂.symm))
  · exact .inr (h₁ (by rw [hh]) (by rw [hh]) (by rw [hh]))
  · exact .inr (h₁ (by rw [hh]) (by rw [hh]) (by rw [hh]))

theorem scalar_ratio {a μ : ℝ} (ha : 0 < a) (ht : 0 < θ) (hu : Real.exp θ ≤ H)
    (hl : a*Real.exp (-θ) < μ) (he : μ=a ∨ μ=2*a*Real.exp (-θ) ∧ 2 ≤ Real.exp θ) :
    a*Real.sinh θ ≤ H^2*(a*Real.sinh θ-|a*Real.cosh θ-μ|) := by
  have hp := Real.one_lt_exp_iff.mpr ht
  have hh : 0 ≤ a*Real.cosh θ-μ := by
    rcases he with h|h
    · exact sub_nonneg.mpr (h.le.trans (le_mul_of_one_le_right ha.le (Real.one_le_cosh _)))
    · rw [h.1,Real.cosh_eq,Real.exp_neg]
      apply sub_nonneg.mpr
      field_simp; nlinarith [h.2]
  rw [abs_of_nonneg hh,show a*Real.sinh θ-(a*Real.cosh θ-μ) = μ-a*Real.exp (-θ) by
    rw [Real.sinh_eq,Real.cosh_eq];ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hu 2) (sub_nonneg.mpr hl.le))
  rcases he with h|h
  · have h₁ : a*Real.sinh θ = (Real.exp θ+1)/2*(μ-a*Real.exp (-θ)) := by
      rw [h,Real.sinh_eq,Real.exp_neg]; field_simp; ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr hl.le)
  · rw [h.1,Real.sinh_eq,Real.exp_neg]
    field_simp
    nlinarith [mul_pos ha (sq_pos_of_pos (Real.exp_pos θ))]

end PolyCircuit
end OpenLoop
end
