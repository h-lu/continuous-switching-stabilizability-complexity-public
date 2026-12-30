module

public import OpenSwitch.Proofs.OmittedLap

/-!
Track a diagonal contraction to a limit where the ratio of two readouts becomes arbitrarily
large.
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

abbrev east : QVec 2 := ![1,0]
abbrev focus (q : ℚ) := affineLetter q 0

theorem focus_mul (a b : ℚ) : focus a * focus b = focus (a*b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [focus,affineLetter,Matrix.mul_apply,Fin.sum_univ_two]

theorem focus_one : focus 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [focus,affineLetter]

theorem focus_det (q : ℚ) : (focus q).det=q := by simp [focus,affineLetter,Matrix.det_fin_two]

theorem project_east (x : QVec 3) :
    (quad (focus 0)).mulVec x = (x 0+x 1) • ray east := by
  ext i; fin_cases i <;>
    norm_num [quad,focus,affineLetter,Matrix.mulVec,dotProduct,Fin.sum_univ_three,ray,east]
    <;> ring

theorem focus_start (q : ℚ) :
    (quad (focus q)).mulVec storedStart = q^2 • storedStart := by
  ext i; fin_cases i <;>
    norm_num [quad,focus,affineLetter,Matrix.mulVec,dotProduct,Fin.sum_univ_three,storedStart]
    <;> ring

def through (l : QVec 3) (B : RatMat 2) (x : QVec 3) (q : ℚ) :=
  pairQ l ((actQ B).mulVec ((quad (focus q)).mulVec x))

theorem through_cont (l : QVec 3) (B : RatMat 2) (x : QVec 3) :
    Continuous (through l B x) := by
  have hq : Continuous fun q => quad (focus q) := by
    apply continuous_matrix; intro i j
    fin_cases i <;> fin_cases j <;> simp [quad,focus,affineLetter] <;> fun_prop
  unfold through pairQ Matrix.mulVec dotProduct
  fun_prop

theorem through_zero (l : QVec 3) (B : RatMat 2) (x : QVec 3) :
    through l B x 0 = (x 0 + x 1) * pairQ l ((actQ B).mulVec (ray east)) := by
  rw [through,project_east,Matrix.mulVec_smul,pair_right]

theorem through_start (l : QVec 3) (B : RatMat 2) (a q : ℚ) :
    through l B (a • storedStart) q = a*q^2*pairQ l ((actQ B).mulVec storedStart) := by
  simp only [through,Matrix.mulVec_smul,focus_start,pair_right,mul_assoc]

theorem focus_ratio {l x : QVec 3} {B : RatMat 2} {a : ℚ}
    (hd : 0 < D) (hu : D < 1) (ha : 0 < a) (hx : 0 < x 0+x 1)
    (h₁ : 0 < pairQ l ((actQ B).mulVec (ray east)))
    (h₂ : pairQ l ((actQ B).mulVec storedStart) < 0) (r : ℝ) :
    ∃ k : ℕ, through l B (a • storedStart) (D^k) < 0 ∧
      r*(-(through l B (a • storedStart) (D^k):ℝ)) < (through l B x (D^k):ℝ) := by
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hu
  have ht (y) := (Rat.continuous_coe_real |>.comp (through_cont l B y)).continuousAt.tendsto.comp hs
  have h₀ : r * -(through l B (a • storedStart) 0:ℝ) < (through l B x 0:ℝ) := by
    rw [through_start,through_zero]
    simpa using (show (0:ℝ) < ((x 0+x 1) * pairQ l ((actQ B).mulVec (ray east)):ℚ) by
      exact_mod_cast mul_pos hx h₁)
  obtain ⟨k,hk⟩ := (Tendsto.eventually_lt
    ((ht (a • storedStart)).neg.const_mul r) (ht x) h₀).exists
  exact ⟨k,by rw [through_start]; exact mul_neg_of_pos_of_neg (by positivity) h₂,hk⟩

end PolyCircuit
end OpenLoop
end
