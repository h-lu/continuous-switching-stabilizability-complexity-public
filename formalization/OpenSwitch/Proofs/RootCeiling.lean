module

public import OpenSwitch.Proofs.PolyMass

/-!
Use leading-term domination to bound roots and pairs of real arguments of an integer
polynomial.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace StrictReal
open Timed


open Polynomial
abbrev IPoly := Polynomial ℤ
abbrev BiPoly := Polynomial IPoly
def atReal (t : ℝ) : IPoly →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) t
def atPair (w h : ℝ) : BiPoly →+* ℝ := eval₂RingHom (atReal h) w

variable {R : Type} [CommRing R]

theorem dominate {p : Polynomial R} (hp : p ≠ 0) (φ : R →+* ℝ)
    (hl : 1 ≤ |φ p.leadingCoeff|) {x : ℝ}
    (hx : (∑ i ∈ p.support, |φ (p.coeff i)|) + 1 ≤ x) :
    1 ≤ |p.eval₂ φ x| := by
  have htop := natDegree_mem_support_of_ne_zero hp
  have hx1 : 1 ≤ x := le_trans (by simp only [le_add_iff_nonneg_left]; positivity) hx
  let v := fun i => φ (p.coeff i) * x ^ i
  have he : p.eval₂ φ x = v p.natDegree + ∑ i ∈ p.support.erase p.natDegree, v i := by
    rw [eval₂_eq_sum,sum_def,Finset.add_sum_erase _ v htop]
  by_cases h : p.natDegree = 0
  · rw [eval₂_eq_sum_range,h]
    simpa [leadingCoeff,h] using hl
  let b := p.natDegree - 1
  have hb : 1 ≤ x ^ b := one_le_pow₀ hx1
  have hl' : x*x^b ≤ |v p.natDegree| := by
    rw [show x * x ^ b = x ^ p.natDegree by
      rw [← pow_succ',show b+1 = p.natDegree by unfold b; omega]]
    unfold v
    rw [abs_mul,abs_of_nonneg (show 0 ≤ x ^ p.natDegree by positivity)]
    exact le_mul_of_one_le_left (by positivity) hl
  have ht : |∑ i ∈ p.support.erase p.natDegree, v i| ≤
      (∑ i ∈ p.support, |φ (p.coeff i)|) * x ^ b := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (g := fun i => |φ (p.coeff i)| * x ^ b) ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) (by intros; positivity))
    intro i hi
    have hu := Finset.mem_erase.mp hi
    have hm := le_natDegree_of_mem_supp _ hu.2
    unfold v
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ x ^ i)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by unfold b; omega)) (abs_nonneg _)
  rw [he]
  have hg := abs_sub (v p.natDegree + ∑ i ∈ p.support.erase p.natDegree, v i)
    (∑ i ∈ p.support.erase p.natDegree, v i)
  rw [add_sub_cancel_right] at hg
  linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ x ^ b by positivity)]

theorem int_dominate {p : IPoly} (hp : p ≠ 0) {x : ℝ} (hx : (mass p : ℝ)+1 ≤ x) :
    1 ≤ |atReal x p| := by
  apply dominate hp
  · have hh := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
    simp only [Int.coe_castRingHom,← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hh
  · change ((∑ i ∈ p.support, (p.coeff i).natAbs : ℕ) : ℝ)+1 ≤ x at hx
    simpa only [Nat.cast_sum,Int.coe_castRingHom,← Int.cast_abs,← Int.natCast_natAbs,
      Int.cast_natCast] using hx

theorem atReal_cont (p : IPoly) : Continuous (fun t => atReal t p) := by
  change Continuous (fun t => p.eval₂ (Int.castRingHom ℝ) t)
  simp only [eval₂_eq_sum,sum_def]
  fun_prop

theorem bounded_pairs {H : BiPoly} (hH : H ≠ 0) {M K : ℝ} (hK : (mass H : ℝ)+1 ≤ K) :
    ∃ B : ℝ, ∀ w t : ℝ, B ≤ w → K ≤ t → t ≤ M → atPair w t H ≠ 0 := by
  let v : ℝ → ℝ := fun t => (∑ i ∈ H.support, |atReal t (H.coeff i)|)+1
  have hc : Continuous v := (continuous_finsetSum _ fun i _ => (atReal_cont _).abs).add
    continuous_const
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := K) (b := M)).bddAbove_image hc.continuousOn
  refine ⟨B,fun w t hw ht hu => ?_⟩
  have he : 1 ≤ |atReal t H.leadingCoeff| :=
    int_dominate (leadingCoeff_ne_zero.mpr hH) (le_trans
      (add_le_add_left (Nat.cast_le.mpr (mass_coeff H H.natDegree)) 1) (hK.trans ht))
  have hd : 1 ≤ |atPair w t H| := dominate hH (atReal t) he
    (le_trans (hB (mem_image_of_mem v ⟨ht,hu⟩)) hw)
  exact abs_pos.mp (lt_of_lt_of_le zero_lt_one hd)

end StrictReal
end OpenLoop
end
