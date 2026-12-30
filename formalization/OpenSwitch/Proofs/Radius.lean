module

public import OpenSwitch.Proofs.Words
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Power growth in the real operator norm

The embedding lemma is reused from Haibo Lu, structurally-aligned-switched-dae-lean,
DAE/Spectral.lean, revision 61b6e661764bf97cf977b8785dfcfecac1ee7b5f (Apache-2.0).
Here it is in the OpenLoop namespace and is applied directly to the frozen matrices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

/-- Equivalent norms on the image of an algebra embedding give identical
power growth. The codomain can have larger real dimension. -/
lemma radius_embedding {R S : Type} [NormedRing R] [NormedRing S]
    [NormedAlgebra ℝ R] [NormedAlgebra ℝ S]
    [FiniteDimensional ℝ R] [FiniteDimensional ℝ S]
    (f : R →ₐ[ℝ] S) (hf : Function.Injective f) (x : R) :
    gelfandRadius (f x) = gelfandRadius x := by
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf)
  apply le_antisymm
  · refine gelfandRadius_le_of_norm_pow_le ‖f.toLinearMap.toContinuousLinearMap‖ fun n => ?_
    rw [← map_pow]
    exact f.toLinearMap.toContinuousLinearMap.le_opNorm _
  · refine gelfandRadius_le_of_norm_pow_le ‖g.toContinuousLinearMap‖ fun n => ?_
    rw [← map_pow]
    have he : g (f (x ^ n)) = x ^ n := DFunLike.congr_fun hg _
    simpa only [he] using (show ‖g (f (x ^ n))‖ ≤ ‖g.toContinuousLinearMap‖ * ‖f (x ^ n)‖ from
      g.toContinuousLinearMap.le_opNorm _)


abbrev CMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def complexify : Mat d →ₐ[ℝ] CMat d := (Algebra.ofId ℝ ℂ).mapMatrix

theorem complexify_inj : Function.Injective (complexify (d := d)) :=
  Matrix.map_injective Complex.ofReal_injective

theorem eig_def (B : Mat d) : eig B = spectrum ℂ (complexify B) := rfl

theorem eig_compact (B : Mat d) : IsCompact (eig B) :=
  spectrum.isCompact (𝕜 := ℂ) (complexify B)

theorem complex_radius (B : Mat d) :
    spectralRadius ℂ (complexify B) = ENNReal.ofReal (gelfandRadius B) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, radius_embedding _ complexify_inj]

theorem eig_bound {B : Mat d} {z : ℂ} (hz : z ∈ eig B) : ‖z‖ ≤ gelfandRadius B := by
  rw [← ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg B), ← complex_radius,
    spectralRadius_eq_of_unital]
  exact le_iSup₂_of_le z hz (by rw [ENNReal.coe_nnreal_eq]; exact le_rfl)

variable [NeZero d]

theorem eig_nonempty (B : Mat d) : (eig B).Nonempty :=
  spectrum.nonempty (complexify B)

theorem eig_max (B : Mat d) : ∃ z ∈ eig B, ‖z‖ = gelfandRadius B := by
  obtain ⟨z,hz,he⟩ := spectrum.exists_nnNorm_eq_spectralRadius (complexify B)
  rw [complex_radius, ENNReal.coe_nnreal_eq] at he
  exact ⟨z,hz,(ENNReal.ofReal_eq_ofReal_iff (norm_nonneg z) (gelfandRadius_nonneg B)).mp he⟩

theorem radius_eq (B : Mat d) : radius B = gelfandRadius B :=
  IsGreatest.csSup_eq ⟨eig_max B, by rintro _ ⟨z,hz,rfl⟩; exact eig_bound hz⟩

theorem radius_nonneg (B : Mat d) : 0 ≤ radius B :=
  (radius_eq B).symm ▸ gelfandRadius_nonneg B

theorem radius_pos {B : Mat d} (hB : IsUnit B) : 0 < radius B := by
  rw [radius_eq]
  obtain ⟨z,hz,he⟩ := eig_max B
  rw [← he, norm_pos_iff]
  rintro rfl
  exact (spectrum.zero_notMem_iff ℂ).mpr (hB.map complexify) hz

theorem radius_le_norm (B : Mat d) : radius B ≤ ‖B‖ := by
  rw [radius_eq]
  exact gelfandRadius_le_norm _

theorem radius_pow (B : Mat d) (n : ℕ) : radius (B ^ n) = radius B ^ n := by
  rw [radius_eq, radius_eq, gelfandRadius_pow]

theorem radius_smul (t : ℝ) (B : Mat d) : radius (t • B) = |t| * radius B := by
  rw [radius_eq, radius_eq, gelfandRadius_smul, Real.norm_eq_abs]

theorem radius_lt_one_iff {B : Mat d} :
    radius B < 1 ↔ ∃ n : ℕ, 0 < n ∧ ‖B ^ n‖ < 1 := by
  constructor
  · rw [radius_eq]
    intro h
    obtain ⟨r,hr,hr'⟩ := exists_between h
    obtain ⟨C,hC,hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B hr
    have h0 := (gelfandRadius_nonneg B).trans hr.le
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hr').const_mul C
    rw [mul_zero] at hlim
    obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop 0).and
      (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
    exact ⟨n,hn,lt_of_le_of_lt (hpow n) hn'⟩
  · rintro ⟨n,_,hn⟩
    by_contra! h
    have hh := one_le_pow₀ h (n := n)
    rw [← radius_pow] at hh
    exact hn.not_ge (hh.trans (radius_le_norm _))

end OpenLoop
end
