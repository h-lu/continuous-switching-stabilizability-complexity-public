module

public import OpenSwitch.Proofs.JumpFormula
public import OpenSwitch.Proofs.Euler

/-!
Compute a sufficient rational scale from the positive margins and entry costs of all jumps.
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

def margin (v : QVec 3) : ℚ := (v 0^2-v 1^2-v 2^2)/(2*v 0)

theorem margin_spec {v : QVec 3} (hv : 0 < leastValue (asReal v)) :
    0 < margin v ∧ (margin v:ℝ) ≤ leastValue (asReal v) := by
  let X := asReal v
  change 0 < X 0-rad X at hv
  have hp : 0 < X 0 := by linarith [rad_nonneg X]
  have hh : (margin v:ℝ) = (X 0^2-rad X^2)/(2*X 0) := by
    rw [rad_sq,sub_add_eq_sub_sub]
    simp [margin,X,asReal]
  rw [← Rat.cast_pos (K := ℝ),hh]
  refine ⟨div_pos (by nlinarith [rad_nonneg X]) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity)]
  change _ ≤ (X 0-rad X)*_
  nlinarith [sq_nonneg (X 0-rad X)]

theorem min_matrix {M : Mat 3} (hx : Lorentz X) :
    -(Search.mass M*X 0) ≤ leastValue (M.mulVec X) := by
  have h : ∑ i, |M.mulVec X i| ≤ Search.mass M*X 0 := by
    rw [Search.mass,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Matrix.mulVec,dotProduct,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (lor_bound hx _) (abs_nonneg _)
  rw [Fin.sum_univ_three] at h
  have ht := length_le_sum ![M.mulVec X 1,M.mulVec X 2]
  simp only [length₂,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at ht
  unfold leastValue
  linarith [neg_abs_le (M.mulVec X 0)]

theorem scaled_min {M : Mat 3} {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hx : Lorentz X) :
    -(Search.mass M*X 0) ≤ leastValue (a • M.mulVec X) := by
  rw [least_smul ha]
  have hp : 0 ≤ Search.mass M*X 0 :=
    mul_nonneg ((norm_nonneg _).trans (Search.norm_le_mass _)) (lor_time hx)
  exact (show -(Search.mass M * X 0) ≤ a * -(Search.mass M * X 0) by nlinarith).trans
    (mul_le_mul_of_nonneg_left (min_matrix hx) ha)

def cost (B C : RatMat 3) (v : QVec 3) (L : ℚ) : ℚ :=
  |(L + Search.sizeQ B + Search.sizeQ C) / margin v|

def jumpCost (P : Preset m n h) (s : Fin h) (j : Fin n) (L : ℚ) : ℚ :=
  cost (crossRead P s j 1) (crossRead P s j (-1)) (pole P s j) L

def fitSize (P : Preset m n h) (L : ℚ) : ℚ :=
  (1 + ∑ s : Fin h, ∑ j : Fin n, jumpCost P s j L)⁻¹

theorem fit_bound (P : Preset m n h) (L : ℚ) :
    0 < fitSize P L ∧ fitSize P L ≤ 1 ∧
      ∀ s j, jumpCost P s j L ≤ (fitSize P L)⁻¹-fitSize P L := by
  have ht (s j) : 0 ≤ jumpCost P s j L := abs_nonneg _
  have hh (s) : 0 ≤ ∑ j, jumpCost P s j L := Finset.sum_nonneg fun _ _ => ht _ _
  have hp : 0 ≤ ∑ s, ∑ j, jumpCost P s j L := Finset.sum_nonneg fun _ _ => hh _
  have h1 : fitSize P L ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨by unfold fitSize; positivity,h1,?_⟩
  intro s j
  have h₂ := (Finset.single_le_sum (s := Finset.univ) (f := fun j => jumpCost P s j L)
    (fun _ _ => ht _ _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun s => ∑ j, jumpCost P s j L)
      (fun _ _ => hh _) (Finset.mem_univ s))
  rw [show (fitSize P L)⁻¹ = 1 + ∑ s, ∑ j, jumpCost P s j L by rw [fitSize,inv_inv]]
  linarith

theorem jump_least {ε L : ℚ} (ha : FixedData A P) (he : 0 < ε) (hu : ε ≤ 1)
    (hn : j ≠ P.vertex s) (hh : ¬ NextVertex j (P.vertex s))
    (hb : jumpCost P s j L ≤ ε⁻¹-ε) (hx : Lorentz X) :
    (L:ℝ)*X 0 ≤ leastValue ((realMat (crossRead P s j ε)).mulVec X) := by
  have hc := pole_pos ha hn hh
  obtain ⟨hp,hm⟩ := margin_spec hc
  have hf := (div_le_iff₀ hp).mp ((le_abs_self _).trans hb)
  have hq : (L:ℝ) + Search.mass (realMat (crossRead P s j 1)) +
      Search.mass (realMat (crossRead P s j (-1))) ≤
      ((ε:ℝ)⁻¹-ε)*(margin (pole P s j) : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hf
  have hg : 0 ≤ (ε:ℝ)⁻¹-ε := by
    have he' : 0 ≤ ε⁻¹-ε := (abs_nonneg _).trans hb
    exact_mod_cast he'
  have hh' := mul_le_mul_of_nonneg_right (hq.trans (mul_le_mul_of_nonneg_left hm hg)) (lor_time hx)
  rw [jump_formula P s j he,realMat_add,realMat_add,realMat_smul,realMat_smul,realMat_smul,
    Matrix.add_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    first_real]
  push_cast
  refine le_trans ?_ (least_add _ _)
  rw [least_smul hg,least_smul (lor_time hx)]
  refine le_trans ?_ (add_le_add (least_add _ _) le_rfl)
  have ha' : 0 < (ε:ℝ) := by exact_mod_cast he
  have hb' : (ε:ℝ) ≤ 1 := by exact_mod_cast hu
  have h₁ := scaled_min (M := realMat (crossRead P s j 1)) (a := (1+ε)/2)
    (by linarith) (by linarith) hx
  have h₂ := scaled_min (M := realMat (crossRead P s j (-1))) (a := (1-ε)/2)
    (by linarith) (by linarith) hx
  linarith

end PolyCircuit
end OpenLoop
end
