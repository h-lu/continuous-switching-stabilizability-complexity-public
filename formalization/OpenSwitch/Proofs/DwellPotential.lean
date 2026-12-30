module

public import OpenSwitch.Proofs.PairEstimate

/-! A homogeneous potential on the lifted shifted system. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Dwell

structure Data (M : Mat n) (u v h : ℝ) : Prop where
  sym : Symmetric M
  diag : ∀ i, M i i = 1
  entry : ∀ i j, M i j ∈ Icc (0:ℝ) 1
  test : ∀ z, (∀ i, 0 ≤ z i) → 0 ≤ gap M h z
  pos : 0 < v
  le : v ≤ u
  fact : u*v = h
  lt : h < 1

def omega (u v : ℝ) := Real.sqrt ((u-v)/u)
def coeff (u v : ℝ) := omega u v / (2*v)
def limit (u v h : ℝ) := 1 / Real.sqrt h + coeff u v
def H (M : Mat n) (u v : ℝ) (z : Vec n) (y : ℝ) :=
  (∑ j, z j) + coeff u v * Real.sqrt (y^2 - quad M z)

variable {M : Mat n} {u v h : ℝ} {z : Vec n} {y : ℝ}

namespace Data
variable (D : Data M u v h)
include D

theorem up : 0 < u := D.pos.trans_le D.le
theorem hp : 0 < h := D.fact ▸ mul_pos D.up D.pos

theorem om_eq : u * (omega u v)^2 = u-v := by
  rw [omega,Real.sq_sqrt (div_nonneg (sub_nonneg.mpr D.le) D.up.le),
    mul_div_cancel₀ _ D.up.ne']

theorem coefficient : 0 ≤ coeff u v :=
  div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) D.pos.le)

theorem limit_pos : 0 < limit u v h :=
  add_pos_of_pos_of_nonneg (one_div_pos.mpr (Real.sqrt_pos.mpr D.hp)) D.coefficient

theorem column (hz : ∀ i, 0 ≤ z i) (i : Fin n) :
    0 ≤ M.mulVec z i ∧ M.mulVec z i ≤ ∑ j, z j := by
  unfold Matrix.mulVec dotProduct
  exact ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (D.entry i j).1 (hz j)),
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (hz j) (D.entry i j).2⟩

theorem quad_pos (hz : ∀ i, 0 ≤ z i) : 0 ≤ quad M z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (D.column hz i).1

theorem mass_le (hz : ∀ i, 0 ≤ z i) (hy : 0 < y) (hw : 0 ≤ y^2 - quad M z) :
    ∑ i, z i ≤ 1 / Real.sqrt h * y := by
  have hs := Real.sqrt_pos.mpr D.hp
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hs]
  apply (sq_le_sq₀ (mul_nonneg (Finset.sum_nonneg fun i _ => hz i) hs.le) hy.le).mp
  rw [mul_pow,Real.sq_sqrt D.hp.le,mul_comm]
  exact (sub_nonneg.mp (D.test z hz)).trans (sub_nonneg.mp hw)

theorem H_le (hz : ∀ i, 0 ≤ z i) (hy : 0 < y) (hw : 0 ≤ y^2 - quad M z) :
    H M u v z y ≤ limit u v h * y := by
  rw [H,limit,add_mul]
  refine add_le_add (D.mass_le hz hy hw) (mul_le_mul_of_nonneg_left ?_ D.coefficient)
  exact (Real.sqrt_le_iff.mpr ⟨hy.le,sub_le_self _ (D.quad_pos hz)⟩)

theorem H_nonneg (hz : ∀ i, 0 ≤ z i) (y : ℝ) : 0 ≤ H M u v z y :=
  add_nonneg (Finset.sum_nonneg fun i _ => hz i)
    (mul_nonneg D.coefficient (Real.sqrt_nonneg _))

theorem H_algebra {r q g : ℝ} (hg : 0 < g) (hy : 0 < y) (hw : g^2 = y^2-q)
    (hq : h*r^2 ≤ q) :
    q - h*r^2 ≤ 2*y*((-u*r+y) + coeff u v * ((-2*v*(y^2-q)+2*(u-v)*q)/(2*g))) := by
  let a := omega u v
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hae : u*a^2 = u-v := D.om_eq
  have hv := D.pos
  have hu := D.up
  have h₁ : y - (v*r+a*g) ≤ (-u*r+y) + coeff u v *
      ((-2*v*(y^2-q)+2*(u-v)*q)/(2*g)) := by
    rw [show coeff u v = a/(2*v) from rfl,← hw]
    field_simp
    have he : a * (v*(g-u*a*r)^2 + (u-v)*(q-u*v*r^2)) ≥ 0 := by
      apply mul_nonneg ha
      apply add_nonneg (mul_nonneg hv.le (sq_nonneg _))
      exact mul_nonneg (sub_nonneg.mpr D.le) (sub_nonneg.mpr (by rwa [D.fact]))
    linarith only [he,congrArg (fun x => x * (2*v*g*r - a*u*v*r^2)) hae]
  have h₂ : (v*r+a*g)^2 ≤ h*r^2+g^2 := by
    rw [← D.fact]
    apply le_of_mul_le_mul_left _ hu
    linarith only [mul_nonneg hv.le (sq_nonneg (u*a*r-g)),
      congrArg (fun x => x * (g^2 + u*v*r^2)) hae]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  linarith only [hw,h₂,sq_nonneg (y-(v*r+a*g))]

end Data
end Dwell
end OpenLoop
end
