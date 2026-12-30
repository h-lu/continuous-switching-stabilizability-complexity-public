module

public import OpenSwitch.Proofs.Specialize

/-!
Relate a digit operation to a guarded transition and separate the rational codes of periodic
targets.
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
variable {z t : FractionZ} {P : ℚ} {B : ℕ}

theorem connect_of_equation {d a b : ℚ} (hy : |y| ≤ 4) (hb : |D^4*b| < 1/8)
    (h : x-d*(1+D^4*a*x) = D^4*(y/(1-D^4*b*y))*(1+D^4*a*x)) :
    Connect D d a b x y := by
  have hh : 1/2 ≤ 1-D^4*b*y := by
    have hh := mul_le_mul hb.le hy (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hh
    linarith [le_abs_self (D^4*b*y)]
  have hn : 0 < 1-D^4*b*y := by linarith
  let q := y/(1-D^4*b*y)
  have hq : q*(1-D^4*b*y) = y := div_mul_cancel₀ _ hn.ne'
  have he : x = (d+D^4*q)*(1+D^4*a*x) := by linear_combination h
  have he' : 1+(-D^4*a)*(d+D^4*q) ≠ 0 := by
    have hu : (1+(-D^4*a)*(d+D^4*q))*(1+D^4*a*x) = 1 := by
      linear_combination D^4*a*he
    exact left_ne_zero_of_mul (hu.symm ▸ one_ne_zero)
  have hf : 1+D^4*b*q ≠ 0 := by
    have hu : (1+D^4*b*q)*(1-D^4*b*y) = 1 := by
      linear_combination D^4*b*hq
    exact left_ne_zero_of_mul (hu.symm ▸ one_ne_zero)
  refine ⟨q,?_,(eq_div_iff he').mpr ?_,(eq_div_iff hf).mpr ?_⟩
  · unfold q
    rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
    linarith
  · linear_combination he
  · linear_combination -hq

theorem pol_op (o : DigitOp) (h : Digit.GoodOp o) :
    o = Digit.op o.a.divX o.digit o.b.divX := by
  have ha := X_mul_divX_add o.a
  have hb := X_mul_divX_add o.b
  rw [show o.a.coeff 0 = 0 from h.1,map_zero,add_zero] at ha
  rw [show o.b.coeff 0 = 0 from h.2,map_zero,add_zero] at hb
  simp [Digit.op,ha,hb]

theorem value_move (o : DigitOp) (h : Digit.GoodOp o) (hx : Value (D^4) z x)
    (hy : Value (D^4) t y) (hb : |D^4*twist o.b D| < 1/8) (he : |y| ≤ 4)
    (ht : digitMove o z t) : Connect D o.digit (twist o.a D) (twist o.b D) x y := by
  obtain ⟨s,hs,hn,hu⟩ := hx
  have hc : GraphCode.Code.Run digitMove (Digit.del o.a.divX o.digit o.b.divX) z t := by
    change digitMove (Digit.op o.a.divX o.digit o.b.divX) z t
    rw [← pol_op o h]
    exact ht
  obtain ⟨N,hN,hr⟩ := Digit.lift_step hs hc
  have h₁ := congrArg (ev (D^4)) hN
  have h₂ := hy.rel hr
  simp only [map_sub,map_add,map_mul,ev_X,ev_C,hu] at h₁ h₂
  unfold twist at hb ⊢
  apply connect_of_equation he hb
  have hq : 1-D^4*ev (D^4) o.b.divX*y ≠ 0 := by
    have hh := mul_le_mul hb.le he (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hh
    linarith [le_abs_self (D^4*ev (D^4) o.b.divX*y)]
  rw [← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff hq]
  apply mul_left_cancel₀ hn
  linear_combination -(1-D^4*ev (D^4) o.b.divX*y)*h₁ + D^4*h₂

def code (P : ℚ) (n : ℕ) := P^(n-1)/(1-P^n)

theorem code_pos (hP : 0 < P) (hp : P < 1) (hn : 0 < n) : 0 < code P n :=
  div_pos (pow_pos hP _) (sub_pos.mpr (pow_lt_one₀ hP.le hp hn.ne'))

theorem period_value (hP : 0 < P) (hp : P < 1) (hn : 0 < n) :
    Value P (periodic n) (code P n) := by
  have hh := (Digit.period_rep hn).norm
  have ht := sub_pos.mpr (pow_lt_one₀ hP.le hp hn.ne')
  refine ⟨_,Digit.eq_refl hh,?_,?_⟩
  · simpa [periodic] using ht.ne'
  · simp [periodic,code,div_mul_cancel₀ _ ht.ne']

theorem code_small (hP : 0 < P) (hp : P < 1/64) (hn : 2 ≤ n) : code P n ≤ 2*P := by
  have hh := pow_le_of_le_one (n := n) hP.le (by linarith) (by omega)
  have ht := pow_le_of_le_one (n := n-1) hP.le (by linarith) (by omega)
  unfold code
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem spaced (hP : 0 < P) (hp : P < 1/64) (hn : 0 < n) (hm : n < m) :
    2*code P m < code P n := by
  have h₀ : P < 1 := by linarith
  have hh := pow_le_of_le_one (n := m) hP.le h₀.le (by omega)
  have ht := pow_le_of_le_one (n := n) hP.le h₀.le (by omega)
  have he : P^(m-1) ≤ P^(n-1)*P := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one hP.le h₀.le (by omega)
  have hne : 0 < 1-P^n := by linarith
  have hff : P^(n-1) ≤ code P n := by
    rw [code,le_div_iff₀ hne]
    nlinarith [pow_pos hP n,pow_pos hP (n-1)]
  apply lt_of_lt_of_le _ hff
  rw [code,← mul_div_assoc,div_lt_iff₀ (by linarith)]
  nlinarith [mul_lt_mul_of_pos_left (show 2*P < 1-P^m by linarith) (pow_pos hP (n-1))]

end Letters
end OpenLoop
end
