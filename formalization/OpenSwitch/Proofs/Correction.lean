module

public import OpenSwitch.Proofs.EdgeData

/-!
Correct a readout on two specified columns using the supporting linear forms of the polygon.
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

abbrev Readout := Matrix (Fin 3) (Fin 2) ℚ
abbrev Injection := Matrix (Fin 5) (Fin 3) ℚ
abbrev Retraction := Matrix (Fin 3) (Fin 5) ℚ

def along (a : ℚ) (H : RatMat 3) : QVec 3 := ![a*H 0 0-1,a*H 0 1,a*H 0 2]

def inward (a μ : ℚ) (H : RatMat 3) (r : QVec 2) : QVec 3 :=
  let γ₂ := r 0^2+r 1^2
  ![a*(H 0 1*r 0+H 0 2*r 1)/γ₂,(a*H 0 0-μ)*r 0/γ₂,(a*H 0 0-μ)*r 1/γ₂]

def projRow (v : QVec 2) : QVec 2 := (pairQ v v)⁻¹ • v

def rectOuter {k d : ℕ} (x : QVec k) (y : QVec d) := Matrix.of fun i j => x i*y j

def correct (ε : ℚ) (w b : QVec 2) (l r : QVec 3) : Readout :=
  rectOuter l (projRow w) + ε⁻¹ • rectOuter r (projRow b)

theorem outer_apply {r d : ℕ} (x : QVec r) (u y : QVec d) :
    (rectOuter x u).mulVec y = pairQ u y • x := by
  ext i
  simp [rectOuter,Matrix.mulVec,dotProduct,pairQ,Finset.mul_sum,mul_comm,mul_left_comm]

theorem correct_apply (ε : ℚ) (w b : QVec 2) (l r : QVec 3) (x : QVec 2) :
    (correct ε w b l r).mulVec x =
      pairQ (projRow w) x • l + (ε⁻¹ * pairQ (projRow b) x) • r := by
  rw [correct,Matrix.add_mulVec,Matrix.smul_mulVec,outer_apply,outer_apply,smul_smul]

theorem proj_pair (v x : QVec 2) :
    pairQ (projRow v) x = pairQ v x / pairQ v v := by
  simp [projRow,pairQ,Fin.sum_univ_two,div_eq_mul_inv]; ring

theorem pair_pos {v : QVec 2} (hv : v ≠ 0) : 0 < pairQ v v := by
  have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! he
    apply hv; ext k; fin_cases k
    · exact he.1
    · exact he.2
  simp only [pairQ,Fin.sum_univ_two]
  rcases hn with h|h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg (v 0),sq_nonneg (v 1)]

theorem correct_w {w b : QVec 2} (l r : QVec 3) (ε : ℚ)
    (hw : w ≠ 0) (ht : pairQ b w = 0) : (correct ε w b l r).mulVec w = l := by
  rw [correct_apply,proj_pair,proj_pair,div_self (pair_pos hw).ne',ht]
  simp

theorem correct_b {w b : QVec 2} (l r : QVec 3) {ε : ℚ} (he : 0 < ε)
    (hb : b ≠ 0) (ht : pairQ b w = 0) : ε • (correct ε w b l r).mulVec b = r := by
  have hh : pairQ w b = 0 := by simpa [pairQ,mul_comm] using ht
  rw [correct_apply,proj_pair,proj_pair,div_self (pair_pos hb).ne',hh]
  simp [smul_smul,he.ne']

variable {F : RatMat 2} {e : EdgeSpec m} {H : RatMat 3} {u : QVec 2} {v : Vec 2} {θ γ : ℝ}

@[simp] theorem cons_two (a : ℝ) (v : Vec 2) : Fin.cons (α := fun _ : Fin 3 => ℝ) a v 2 = v 1 := rfl

theorem EdgeData.along_eq (h : EdgeData F e H u v θ γ) :
    asReal (along e.a H) = Fin.cons (e.a*Real.cosh θ-1) ((e.a*Real.sinh θ) • v) := by
  have h₀ : (H 0 0:ℝ) = Real.cosh θ := congrFun (congrFun h.mat 0) 0
  have h₁ : (H 0 1:ℝ) = Real.sinh θ*v 0 := congrFun (congrFun h.mat 0) 1
  have h₂ : (H 0 2:ℝ) = Real.sinh θ*v 1 := congrFun (congrFun h.mat 0) 2
  ext i; fin_cases i <;> simp [asReal,along,h₀,h₁,h₂,mul_assoc]

theorem EdgeData.inward_eq (h : EdgeData F e H u v θ γ) :
    asReal (inward e.a e.μ H (Matrix.vecMul u F)) =
      γ⁻¹ • Fin.cons (e.a*Real.sinh θ) ((e.a*Real.cosh θ-e.μ) • v) := by
  have h₀ : (H 0 0:ℝ) = Real.cosh θ := congrFun (congrFun h.mat 0) 0
  have h₁ : (H 0 1:ℝ) = Real.sinh θ*v 0 := congrFun (congrFun h.mat 0) 1
  have h₂ : (H 0 2:ℝ) = Real.sinh θ*v 1 := congrFun (congrFun h.mat 0) 2
  have hr (i : Fin 2) : ((Matrix.vecMul u F i:ℚ):ℝ) = γ*v i := congrFun h.direction i
  have hh : (γ*v 0)^2+(γ*v 1)^2 = γ^2 := by rw [mul_pow,mul_pow,← mul_add,unit_sq h.unit,mul_one]
  have hp := h.scale
  ext i; fin_cases i <;> simp [asReal,inward,h₀,h₁,h₂,hr,hh] <;> field_simp
  linear_combination (e.a:ℝ)*Real.sinh θ * unit_sq h.unit

theorem EdgeData.interior (h : EdgeData F e H u v θ γ) :
    0 < leastValue (asReal (inward e.a e.μ H (Matrix.vecMul u F))) := by
  rw [h.inward_eq,least_smul (inv_pos.mpr h.scale).le]
  apply mul_pos (inv_pos.mpr h.scale)
  change 0 < (e.a:ℝ)*Real.sinh θ -
    Real.sqrt ((((e.a:ℝ)*Real.cosh θ-e.μ)*v 0)^2+(((e.a:ℝ)*Real.cosh θ-e.μ)*v 1)^2)
  rw [mul_pow,mul_pow,← mul_add,unit_sq h.unit,mul_one,Real.sqrt_sq_eq_abs,
    sub_pos,abs_lt,Real.cosh_eq,Real.sinh_eq]
  constructor <;> linarith [h.low,h.high]

end PolyCircuit
end OpenLoop
end
