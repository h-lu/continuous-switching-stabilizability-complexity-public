module

public import Statement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Comparison for absolutely continuous trajectories

An a.e. norm estimate suffices, even at zeros of the trajectory.
The scalar norm is absolutely continuous and its slope can be compared
with the vector slope wherever both derivatives exist.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

section Gronwall

variable {s t K : ℝ}

/-- Integrating factor estimate on one closed interval. -/
theorem weighted_upper {g : ℝ → ℝ} (hst : s ≤ t)
    (hg : AbsolutelyContinuousOnInterval g s t)
    (hd : ∀ᵐ r ∂volume.restrict (Icc s t), ∃ v, HasDerivAt g v r ∧ v ≤ K * g r) :
    g t ≤ Real.exp (K * (t - s)) * g s := by
  let w (r : ℝ) := Real.exp (K * (t - r))
  have hw : ContDiff ℝ 1 w := by
    unfold w
    exact (contDiff_const.mul (contDiff_const.sub contDiff_id)).exp
  have hwd (r : ℝ) : HasDerivAt w (w r * (-K)) r := by
    simpa [w] using (((hasDerivAt_id' r).const_sub t).const_mul K).exp
  have ha := hw.contDiffOn.absolutelyContinuousOnInterval (a := s) (b := t)
  have hh : (fun r => w r * g r) t - (fun r => w r * g r) s ≤ 0 := by
    rw [← (ha.fun_mul hg).integral_deriv_eq_sub, intervalIntegral.integral_of_le hst]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hd] with r hr
    obtain ⟨v, hv, hvK⟩ := hr
    rw [((hwd r).fun_mul hv).deriv]
    change w r * -K * g r + w r * v ≤ 0
    linarith only [mul_le_mul_of_nonneg_left hvK (show 0 ≤ w r from (Real.exp_pos _).le)]
  simpa [w] using sub_nonpos.mp hh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem abs_deriv_norm_le {f : ℝ → E} {x : ℝ} {v : E} {r : ℝ}
    (hv : HasDerivAt f v x) (hr : HasDerivAt (fun y => ‖f y‖) r x) :
    |r| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  refine le_of_tendsto_of_tendsto' (hasDerivAt_iff_tendsto_slope.mp hr).norm
    (hasDerivAt_iff_tendsto_slope.mp hv).norm fun y => ?_
  rw [slope_def_module, slope_def_module, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _)
    (norm_nonneg _)

/-- Forward and reverse estimates with the very same bound. -/
theorem ac_norm_bounds {f : ℝ → E} (hst : s ≤ t)
    (hf : AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ r ∂volume.restrict (Icc s t), ∃ v, HasDerivAt f v r ∧ ‖v‖ ≤ K * ‖f r‖) :
    Real.exp (-K * (t - s)) * ‖f s‖ ≤ ‖f t‖ ∧
      ‖f t‖ ≤ Real.exp (K * (t - s)) * ‖f s‖ := by
  have hg : AbsolutelyContinuousOnInterval (fun r => ‖f r‖) s t :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hf
  have hg' := hg.ae_differentiableAt
  rw [uIcc_of_le hst, ← ae_restrict_iff' measurableSet_Icc] at hg'
  constructor
  · suffices h : -‖f t‖ ≤ Real.exp (-K * (t - s)) * -‖f s‖ by
      rwa [mul_neg, neg_le_neg_iff] at h
    apply weighted_upper (g := fun r => -‖f r‖) hst hg.neg
    filter_upwards [hd, hg'] with r hr h
    obtain ⟨v, hv, hvK⟩ := hr
    refine ⟨_, h.hasDerivAt.fun_neg, ?_⟩
    simpa only [neg_mul_neg] using
      (neg_le_abs _).trans ((abs_deriv_norm_le hv h.hasDerivAt).trans hvK)
  · apply weighted_upper hst hg
    filter_upwards [hd, hg'] with r hr h
    obtain ⟨v, hv, hvK⟩ := hr
    exact ⟨_, h.hasDerivAt, (le_abs_self _).trans ((abs_deriv_norm_le hv h.hasDerivAt).trans hvK)⟩

end Gronwall

/-- Euclidean coordinates used to compare the frozen length to the operator norm. -/
def euclid (d : ℕ) : Vec d ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

@[simp] theorem euclid_norm (x : Vec d) : ‖euclid d x‖ = length₂ x := by
  rw [EuclideanSpace.norm_eq]
  simp [length₂, euclid, Real.norm_eq_abs]

theorem length_nonneg (x : Vec d) : 0 ≤ length₂ x := Real.sqrt_nonneg _

@[simp] theorem length_zero : length₂ (0 : Vec d) = 0 := by simp [length₂]

@[simp] theorem length_eq_zero {x : Vec d} : length₂ x = 0 ↔ x = 0 := by
  rw [← euclid_norm, norm_eq_zero, EmbeddingLike.map_eq_zero_iff]

theorem length_mulVec_le (B : Mat d) (x : Vec d) :
    length₂ (B.mulVec x) ≤ ‖B‖ * length₂ x := by
  rw [← euclid_norm, ← euclid_norm]
  exact Matrix.l2_opNorm_mulVec B (euclid d x)

theorem opNorm_le_of_length {B : Mat d} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, length₂ (B.mulVec x) ≤ C * length₂ x) : ‖B‖ ≤ C := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B).opNorm_le_bound hC
  intro x
  obtain ⟨x, rfl⟩ := (euclid d).surjective x
  change ‖euclid d (B.mulVec x)‖ ≤ C * ‖euclid d x‖
  simpa using h x

/-- The coefficient condition used in the analysis of all clocks. -/
structure Coeff (A : Signal d) (K : ℝ) : Prop where
  meas : AEMeasurable A (volume.restrict (Ici 0))
  nonneg : 0 ≤ K
  bound : ∀ r, 0 ≤ r → ‖A r‖ ≤ K

variable {K s t : ℝ} {A : Signal d} {L : Family m d} {u : Control} {c : Timing}

theorem Allowed.bound {B : Mat d} (h : Allowed L u B) (hL : ∀ i, ‖L i‖ ≤ K) :
    ‖B‖ ≤ K := by
  cases u with
  | listed =>
    obtain ⟨i, rfl⟩ := h
    exact hL i
  | hull =>
    obtain ⟨p, ⟨hp, hs⟩, rfl⟩ := h
    calc
      _ ≤ ∑ i, ‖p i • L i‖ := norm_sum_le _ _
      _ ≤ ∑ i, p i * K := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp i)]
        exact mul_le_mul_of_nonneg_left (hL i) (hp i)
      _ = K := by rw [← Finset.sum_mul, hs, one_mul]

theorem Admissible.coeff (ha : Admissible L u c A) (hK : 0 ≤ K) (hL : ∀ i, ‖L i‖ ≤ K) :
    Coeff A K := ⟨ha.1, hK, fun r hr => (ha.2.1 r hr).bound hL⟩

theorem family_bound (L : Family m d) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ‖L i‖ ≤ K :=
  ⟨∑ i, ‖L i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun i => Finset.single_le_sum (fun j _ => norm_nonneg (L j)) (Finset.mem_univ i)⟩

theorem Admissible.hasBound (ha : Admissible L u c A) : ∃ K, Coeff A K := by
  obtain ⟨k,hk,hl⟩ := family_bound L
  exact ⟨k, ha.coeff hk hl⟩

/-- A local trajectory, with no extension hypothesis at either endpoint. -/
def StateOn (A : Signal d) (x : ℝ → Vec d) (s t : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval x s t ∧
  ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt x ((A r).mulVec (x r)) r

theorem StateOn.bounds {x : ℝ → Vec d} (h : StateOn A x s t) (ha : Coeff A K)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (-K*(t-s)) * length₂ (x s) ≤ length₂ (x t) ∧
      length₂ (x t) ≤ Real.exp (K*(t-s)) * length₂ (x s) := by
  let e := (euclid d).toContinuousLinearMap
  have he : AbsolutelyContinuousOnInterval (e ∘ x) s t :=
    e.lipschitzWith.comp_absolutelyContinuousOnInterval h.1
  simp only [← euclid_norm]
  apply ac_norm_bounds hst he
  filter_upwards [h.2, ae_restrict_mem measurableSet_Icc] with r hr hm
  refine ⟨_, e.hasFDerivAt.comp_hasDerivAt r hr, ?_⟩
  change ‖euclid d ((A r).mulVec (x r))‖ ≤ K * ‖euclid d (x r)‖
  rw [euclid_norm, euclid_norm]
  exact (length_mulVec_le _ _).trans
    (mul_le_mul_of_nonneg_right (ha.bound r (hs.trans hm.1)) (length_nonneg _))

theorem StateOn.unique {x y : ℝ → Vec d} (hx : StateOn A x s t) (hy : StateOn A y s t)
    (ha : Coeff A K) (hs : 0 ≤ s) (hst : s ≤ t) (h : x s = y s) : x t = y t := by
  have hz : StateOn A (x - y) s t := by
    refine ⟨hx.1.sub hy.1, ?_⟩
    filter_upwards [hx.2, hy.2] with r hr hr'
    rw [Pi.sub_apply, Matrix.mulVec_sub]
    exact hr.sub hr'
  have hb := (hz.bounds ha hs hst).2
  rw [Pi.sub_apply, Pi.sub_apply, h, sub_self, length_zero, mul_zero] at hb
  exact sub_eq_zero.mp (length_eq_zero.mp (le_antisymm hb (length_nonneg _)))

theorem Solves.restrict {x : ℝ → Vec d} (hx : Solves A s x) {r : ℝ} (hsr : s ≤ r) :
    Solves A r x := by
  intro t ht
  obtain ⟨ha,hb⟩ := hx t (hsr.trans ht)
  exact ⟨ha.mono (by rw [uIcc_of_le ht, uIcc_of_le (hsr.trans ht)]; exact Icc_subset_Icc_left hsr),
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hsr) hb⟩

end OpenLoop
end
