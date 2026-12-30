module

public import OpenSwitch.Proofs.PlanePotential
/-! Two barriers for projective motion yield a triangular or Metzler family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Plane

variable {L : Family m 2} {A B : Mat 2} {x y : Vec 2} {t s : ℝ}

theorem tri_word {w : Word 2} (hw : Legal L .listed .free w) (h : ∀ i, L i 1 0 = 0)
    (t : ℝ) (ht : ∀ i, 0 < blend (L i 0 0) (L i 1 1) t) :
    endpoint w 1 0 = 0 ∧ ∃ a b : ℝ, endpoint w 0 0 = Real.exp a ∧
      endpoint w 1 1 = Real.exp b ∧ 0 ≤ blend a b t := by
  induction w with
  | nil => exact ⟨by simp,0,0,by simp,by simp,by simp [blend]⟩
  | cons p w ih =>
    obtain ⟨⟨hd,i,hi⟩,hw⟩ := legal_cons.mp hw
    obtain ⟨he,a,b,ha,hb,hc⟩ := ih hw
    obtain ⟨hf,hg⟩ := tri_flow _ (h i) hd.1.le
    rw [endpoint_cons,hi]
    refine ⟨?_,a+L i 0 0*p.1,b+L i 1 1*p.1,?_,?_,?_⟩
    · simp [Matrix.mul_apply,Fin.sum_univ_two,hf,he]
    · simp [Matrix.mul_apply,Fin.sum_univ_two,hf,ha,hg,Real.exp_add]
    · simp [Matrix.mul_apply,Fin.sum_univ_two,he,hb,hg,Real.exp_add]
    · have hp := mul_nonneg (ht i).le hd.1.le
      unfold blend at hc hp ⊢
      linarith

theorem tri_unstable (hm : 0 < m) (hL : ∀ i, L i 1 0 = 0) (hp : PairsPositive L) :
    ¬ Stable L .listed .free := by
  intro hs
  obtain ⟨t,ht,hh⟩ := separate (fun i => L i 0 0) (fun i => L i 1 1)
    (fun i j p h => diagonal_pos (by simp [join,hL]) (hp i j p h))
  obtain ⟨w,hw,_,he⟩ := hs.small_word hm trivial zero_lt_one
  obtain ⟨_,a,b,ha,hb,hc⟩ := tri_word hw hL t hh
  have hd (i) : endpoint w i i < 1 := by
    have hm' := length_mulVec_le (endpoint w) (unit i)
    rw [unit_length,mul_one] at hm'
    have hh := ((abs_le_length _ i).trans hm').trans_lt he
    rw [mul_unit] at hh
    exact (le_abs_self _).trans_lt hh
  have h₀ := hd 0
  have h₁ := hd 1
  rw [ha,Real.exp_lt_one_iff] at h₀
  rw [hb,Real.exp_lt_one_iff] at h₁
  rcases ht.1.eq_or_lt with h0|h0
  · rw [← h0] at hc; simp [blend] at hc; linarith
  · exact (not_lt.mpr hc) (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h₀.le) (mul_neg_of_pos_of_neg h0 h₁))

theorem PairsPositive.basis (hp : PairsPositive L) (h : area x y ≠ 0) :
    PairsPositive (fun i => inBasis x y (L i)) := by
  intro i j p ht
  have he : join (inBasis x y (L i)) (inBasis x y (L j)) p =
      inBasis x y (join (L i) (L j) p) := by
    simp only [join,inBasis,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  rw [he,inBasis,(pair_of_area h).symm.abscissa_eq]
  exact hp _ _ _ ht

theorem basis_stable (hm : 0 < m) (hs : Stable L .listed .free) (h : area x y ≠ 0) :
    Stable (fun i => inBasis x y (L i)) .listed .free :=
  (pair_of_area h).symm.stable hm trivial (fun _ => rfl) hs

theorem oriented_metzler (h : 0 < area x y) (hx : 0 ≤ angular A x) (hy : angular A y ≤ 0) :
    Metzler (inBasis x y A) := by
  have h₀ := nonneg_of_mul_nonneg_right (by rw [bottom_left h.ne']; exact hx :
    0 ≤ area x y * inBasis x y A 1 0) h
  have h₁ := nonneg_of_mul_nonneg_right (by rw [top_right h.ne']; exact neg_nonneg.mpr hy :
    0 ≤ area x y * inBasis x y A 0 1) h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem barriers (hn : ¬ CanTurn L) :
    ∃ x y : Vec 2, x ≠ 0 ∧ y ≠ 0 ∧ (∀ i, 0 ≤ angular (L i) x) ∧
      (∀ i, angular (L i) y ≤ 0) ∧ 0 ≤ area x y := by
  unfold CanTurn at hn
  push Not at hn
  obtain ⟨x,hx,hx'⟩ := hn (-1) (Or.inl rfl)
  obtain ⟨y,hy,hy'⟩ := hn 1 (Or.inr rfl)
  simp at hx' hy'
  rcases le_total 0 (area x y) with h|h
  · exact ⟨x,y,hx,hy,hx',hy',h⟩
  · refine ⟨x,-y,hx,neg_ne_zero.mpr hy,hx',fun i => ?_,?_⟩
    · simpa [angular,Matrix.mulVec_neg] using hy' i
    · unfold area at h ⊢; simp only [Pi.neg_apply]; linarith

theorem noTurn_unstable (hm : 0 < m) (hn : ¬ CanTurn L) (hp : PairsPositive L) :
    ¬ Stable L .listed .free := by
  intro hs
  obtain ⟨x,y,hx,hy,hx',hy',h⟩ := barriers hn
  rcases h.eq_or_lt with h0|h0
  · obtain ⟨c,rfl⟩ := area_zero hx h0.symm
    have hc : c ≠ 0 := fun h => hy (by rw [h,zero_smul])
    have he (i) : angular (L i) x = 0 := by
      have hg : angular (L i) (c • x) = c^2 * angular (L i) x := by
        simp [angular,Matrix.mulVec_smul]; ring
      have h' := hy' i
      rw [hg] at h'
      exact le_antisymm (nonpos_of_mul_nonpos_right h' (sq_pos_of_ne_zero hc)) (hx' i)
    let z : Vec 2 := ![-x 1,x 0]
    have hz : area x z ≠ 0 := by
      simp [area,z]
      intro h'
      apply hx
      ext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
    exact tri_unstable hm (fun i => (mul_eq_zero.mp
      ((bottom_left hz (L i)).trans (he i))).resolve_left hz)
      (hp.basis hz) (basis_stable hm hs hz)
  · exact metzler_unstable hm (fun i => oriented_metzler h0 (hx' i) (hy' i))
      (hp.basis h0.ne') (basis_stable hm hs h0.ne')

end Plane
end OpenLoop
end
