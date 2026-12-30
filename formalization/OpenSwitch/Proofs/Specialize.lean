module

public import OpenSwitch.Proofs.FourSteps

/-!
Evaluate a formal digit fraction at a small rational argument while preserving its equivalence
class.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Letters
variable {D R s x y ξ q : ℚ} {u v : QVec 2} {M : RatMat 2}

open Polynomial
open Digit (cc)
variable {z t u' : FractionZ} {P : ℚ} {B : ℕ}

def ev (P : ℚ) : Digit.Poly →+* ℚ := eval₂RingHom (Int.castRingHom ℚ) P
@[simp] theorem ev_X (P : ℚ) : ev P X = P := eval₂_X _ _
@[simp] theorem ev_C (P : ℚ) (i : ℤ) : ev P (C i) = i := eval₂_C _ _

theorem ev_zero (p : Digit.Poly) : ev 0 p = (cc p : ℚ) := by
  rw [p.as_sum_support_C_mul_X_pow]
  simp [map_sum]

theorem ev_limit (p : Digit.Poly) :
    Tendsto (fun D => ev (D^4) p) smallD (𝓝 (ev 0 p)) := by
  rw [p.as_sum_support_C_mul_X_pow]
  simp only [map_sum,map_mul,map_pow,ev_C,ev_X]
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.mul (by simpa using (small_limit.pow 4).pow i)

theorem ev_estimate (p : Digit.Poly) (hP : 0 < P) (hp : P ≤ 1) :
    |ev P p - (cc p : ℚ)| ≤ weightZ p * P := by
  rw [← ev_zero]
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  simp only [map_sum,map_mul,map_pow,ev_C,ev_X,← Finset.sum_sub_distrib]
  unfold weightZ
  rw [Nat.cast_sum,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i=0
  · subst i; simp; positivity
  · rw [zero_pow hi,mul_zero,sub_zero,abs_mul,abs_of_pos (pow_pos hP i)]
    have hc : ((p.coeff i).natAbs : ℚ) = |((p.coeff i : ℤ) : ℚ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [hc]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hP.le hp hi) (abs_nonneg _)

def Value (P : ℚ) (z : FractionZ) (x : ℚ) : Prop :=
  ∃ s, EquivalentZ z s ∧ ev P s.2 ≠ 0 ∧ ev P s.1 = x*ev P s.2

theorem Value.change (h : Value P z x) (he : EquivalentZ z t) : Value P t x := by
  obtain ⟨v,hv,ht⟩ := h
  exact ⟨v,Digit.eq_trans (Digit.eq_symm he) hv,ht⟩

theorem Value.rel (h : Value P z x) (he : EquivalentZ z t) : ev P t.1 = x*ev P t.2 := by
  obtain ⟨v,hv,hn,ht⟩ := h
  have hh := congrArg (ev P) (Digit.eq_trans (Digit.eq_symm he) hv).2.2
  rw [map_mul,map_mul,ht,mul_right_comm x (ev P v.2)] at hh
  exact mul_right_cancel₀ hn hh

theorem Value.eq (h : Value P z x) (g : Value P z y) : x = y := by
  obtain ⟨v,hv,hn,he⟩ := h
  exact mul_right_cancel₀ hn (he.symm.trans (g.rel hv))

theorem value_exists (hs : Digit.Small z) (hw : Digit.Sized B z)
    (hP : 0 < P) (hp : P ≤ 1) (hb : B*P < 1/32) :
    ∃ x, Value P z x ∧ Near (Digit.digit z) x ∧ |x| ≤ 4 := by
  obtain ⟨s,he,ha,hd⟩ := hw
  have h₁ := (ev_estimate s.1 hP hp).trans_lt
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hP.le).trans_lt hb)
  have h₂ := (ev_estimate s.2 hP hp).trans_lt
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hP.le).trans_lt hb)
  rw [show cc s.2 = 1 from he.2.1,Int.cast_one] at h₂
  rw [show cc s.1 = Digit.digit z from (Digit.eq_digit he).symm] at h₁
  have h₃ : |(Digit.digit z : ℚ)| ≤ 3 := by exact_mod_cast hs.2
  have hq : 1/2 < ev P s.2 := by linarith [(abs_lt.mp h₂).1]
  have hp' : 0 < ev P s.2 := by linarith
  have hn : Near (Digit.digit z) (ev P s.1 / ev P s.2) := by
    unfold Near
    rw [div_sub' hp'.ne',mul_comm (ev P s.2),abs_div,abs_of_pos hp',div_lt_iff₀ hp']
    have hl := mul_le_mul h₃ h₂.le (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hl
    have he' := abs_sub (ev P s.1-Digit.digit z) ((Digit.digit z : ℚ)*(ev P s.2-1))
    rw [show ev P s.1-Digit.digit z-(Digit.digit z : ℚ)*(ev P s.2-1) =
      ev P s.1- (Digit.digit z : ℚ)*ev P s.2 by ring] at he'
    linarith
  refine ⟨_,⟨s,he,hp'.ne',(div_mul_cancel₀ _ hp'.ne').symm⟩,hn,?_⟩
  unfold Near at hn
  linarith [abs_sub_abs_le_abs_sub (ev P s.1 / ev P s.2) (Digit.digit z)]

def twist (p : Digit.Poly) (D : ℚ) := ev (D^4) p.divX

theorem twist_eq (p : Digit.Poly) (h : cc p = 0) (D : ℚ) : ev (D^4) p = D^4*twist p D := by
  have he := X_mul_divX_add p
  rw [show p.coeff 0 = 0 from h,map_zero,add_zero] at he
  unfold twist
  simpa only [ev_X] using (congrArg (ev (D^4)) he.symm).trans (map_mul _ _ _)

end Letters
end OpenLoop
end
