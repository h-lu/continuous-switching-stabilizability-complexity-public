module

public import OpenSwitch.Proofs.Separation
/-! Selecting a continuous positive combination of logarithmic velocities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem Stable.small_word [NeZero d] {L : Family m d} {u : Control} {c : Timing}
    (hs : Stable L u c) (hm : 0 < m) (hc : ValidClock c) {ε : ℝ} (he : 0 < ε) :
    ∃ w, Legal L u c w ∧ 0 < elapsed w ∧ ‖endpoint w‖ < ε := by
  obtain ⟨A,ha,h⟩ := hs
  have ht := (h.attractive.tendsto_zero ha.fundamental).norm
  rw [norm_zero] at ht
  obtain ⟨t,⟨ht',hx⟩,hsmall⟩ := ((ha.fundamental.word_times hm ha hc).and_eventually
    (ht.eventually (gt_mem_nhds he))).exists
  obtain ⟨_,h',w,hw,rfl,rfl⟩ := mem_closure_iff.mp hx {X | ‖X‖ < ε}
    (isOpen_lt continuous_norm continuous_const) hsmall
  exact ⟨w,hw,ht',h'⟩

theorem EntryNN.vec_pos {B : Mat d} {x : Vec d} (h : EntryNN B) (hb : IsUnit B)
    (hx : ∀ i, 0 < x i) (i : Fin d) : 0 < B.mulVec x i := by
  have hm : ∃ j, B i j ≠ 0 := by
    by_contra! hh
    have he := congrArg (fun A : Mat d => A i i)
      (Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hb))
    simp [Matrix.mul_apply,hh] at he
  obtain ⟨j,hj⟩ := hm
  exact Finset.sum_pos' (fun k _ => mul_nonneg (h i k) (hx k).le)
    ⟨j,Finset.mem_univ j,mul_pos ((h i j).lt_of_ne (Ne.symm hj)) (hx j)⟩

theorem Metzler.positive_coord [NeZero d] {B : Mat d} (hm : Metzler B)
    (ha : 0 < abscissa B) {x : Vec d} (hx : ∀ i, 0 < x i) :
    ∃ i, 0 < B.mulVec x i := by
  let r := ∑ i, |B i i|
  have hn : EntryNN (B - (-r) • (1 : Mat d)) := by
    intro i j
    by_cases he : i = j
    · subst j
      simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      have h : |B i i| ≤ r := Finset.single_le_sum (f := fun j => |B j j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_le_abs (B i i)]
    · simp [he,hm i j he]
  obtain ⟨z,hz,he⟩ := (abscissa_max B).1
  have hx' : z+r ∈ eig (B - (-r) • 1) := eig_translate.mpr (by simpa using hz)
  have hl : r < radius (B - (-r) • 1) := by
    rw [radius_eq]
    apply lt_of_lt_of_le _ ((Complex.re_le_norm _).trans (eig_bound hx'))
    simp [he,ha]
  obtain ⟨i,hi⟩ := hn.max_coord hx
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul] at hi
  exact ⟨i,by linarith [mul_lt_mul_of_pos_right hl (hx i)]⟩

namespace Plane
variable {L : Family m 2} {A B : Mat 2} {x : Vec 2} {t : ℝ}

theorem join_metzler (ha : Metzler A) (hb : Metzler B) (ht : t ∈ Icc (0:ℝ) 1) :
    Metzler (join A B t) := by
  intro i j hij
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (ha i j hij))
    (mul_nonneg ht.1 (hb i j hij))

def speed (A : Mat 2) (q : ℝ) := A 0 0 + A 0 1 * Real.exp q
def speed' (A : Mat 2) (q : ℝ) := A 1 0 * Real.exp (-q) + A 1 1

theorem log_speed (A : Mat 2) (hx : ∀ i, 0 < x i) :
    A.mulVec x 0 / x 0 = speed A (Real.log (x 1) - Real.log (x 0)) ∧
    A.mulVec x 1 / x 1 = speed' A (Real.log (x 1) - Real.log (x 0)) := by
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,speed,speed',neg_sub,Real.exp_sub,
    Real.exp_log (hx 0),Real.exp_log (hx 1)]
  constructor <;> field_simp [(hx 0).ne',(hx 1).ne']

theorem velocity_select (hm : ∀ i, Metzler (L i)) (hp : PairsPositive L) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ q, f q ∈ Icc (0:ℝ) 1 ∧
       ∀ i, 0 < blend (speed (L i) q) (speed' (L i) q) (f q) := by
  apply separate_cont (fun q i => speed (L i) q) (fun q i => speed' (L i) q)
    (by unfold speed; fun_prop) (by unfold speed'; fun_prop)
  intro q i j p h
  let x : Vec 2 := ![1,Real.exp q]
  have hx (i) : 0 < x i := by fin_cases i <;> simp [x,Real.exp_pos]
  let M := join (L i) (L j) p
  obtain ⟨k,hk⟩ := (join_metzler (hm i) (hm j) h).positive_coord (hp i j p h) hx
  have h' := div_pos hk (hx k)
  have he : Real.log (x 1) - Real.log (x 0) = q := by simp [x]
  fin_cases k
  · left
    change 0 < M.mulVec x 0 / x 0 at h'
    rw [(log_speed M hx).1,he] at h'
    convert h' using 1
    simp [blend,M,join,speed]; ring
  · right
    change 0 < M.mulVec x 1 / x 1 at h'
    rw [(log_speed M hx).2,he] at h'
    convert h' using 1
    simp [blend,M,join,speed']; ring

end Plane
end OpenLoop
end
