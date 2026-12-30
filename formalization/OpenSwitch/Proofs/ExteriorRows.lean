module

public import OpenSwitch.Proofs.Squares

/-!
Use invariance of the exterior cone to bound the rows of every planar product.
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

variable {R : ℚ} {K a b c r : ℝ}

theorem exterior_product (hl : LetterList D R A) (p : List (Fin m)) (x : Vec 2)
    (hx : Exterior R x) : Exterior R ((realMat (discrete A p)).mulVec x) := by
  induction p generalizing x with
  | nil => simpa
  | cons i p ih =>
    rw [disc_cons,realMat_mul,← Matrix.mulVec_mulVec]
    exact ih _ ((hl.2.2.2.2.2 i).2 x hx)

theorem exterior_rows (hl : LetterList D R A) (p : List (Fin m)) :
    let V := realMat (discrete A p)
    |V 1 0| ≤ V 0 0 ∧ |V 1 1| ≤ V 0 0 := by
  have hr : 2 < (R:ℝ) := by exact_mod_cast hl.2.2.1
  let V := realMat (discrete A p)
  have he (x y : ℝ) (hx : Exterior R ![x,y]) :
      R*|V 1 0*x+V 1 1*y| ≤ V 0 0*x+V 0 1*y := by
    simpa [Exterior,Matrix.mulVec,Fin.sum_univ_two,dotProduct,V] using exterior_product hl p ![x,y] hx
  have h₀ : (R:ℝ)*|V 1 0| ≤ V 0 0 := by simpa using he 1 0 (by simp [Exterior])
  have ht (x y : ℝ) (hx : Exterior R ![x,y]) :=
    abs_le.mp (show |(R:ℝ)*(V 1 0*x+V 1 1*y)| ≤ V 0 0*x+V 0 1*y by
      rw [abs_mul,abs_of_pos (by linarith : (0:ℝ) < R)]; exact he _ _ hx)
  have h₁ := ht R 1 (by simp [Exterior])
  have h₂ := ht R (-1) (by simp [Exterior])
  refine ⟨(le_mul_of_one_le_left (abs_nonneg _) (by linarith)).trans h₀,?_⟩
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ)<R)
  have hb : |(R:ℝ)*V 1 1| ≤ (R:ℝ)*V 0 0 := abs_le.mpr ⟨by linarith,by linarith⟩
  rwa [abs_mul,abs_of_pos (by linarith : (0:ℝ)<R)] at hb

theorem mixed_size (hy : Lorentz Y) (hc : |c| ≤ a) (hr : |r| ≤ a) :
    |(a*c+b*r)*Y 0+(a*c-b*r)*Y 1+(a*r+b*c)*Y 2| ≤
    6*(a^2+b^2)*Y 0 := by
  have ha := (abs_nonneg c).trans hc
  have ht (x z : ℝ) (hx : |x| ≤ a) (hz : |z| ≤ a) :
      |a*x+b*z| ≤ 2*(a^2+b^2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha]
    refine (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hz (abs_nonneg _))).trans ?_
    nlinarith [sq_nonneg (a-|b|),sq_abs b,sq_nonneg b]
  have hh : |a*c-b*r| ≤ 2*(a^2+b^2) := by simpa [sub_eq_add_neg] using ht c (-r) hc (by simpa)
  have hb (x : ℝ) (i : Fin 3) (hx : |x| ≤ 2*(a^2+b^2)) :
      |x*Y i| ≤ 2*(a^2+b^2)*Y 0 := by
    rw [abs_mul]; exact mul_le_mul hx (lor_bound hy i) (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [hb _ 0 (ht c r hc hr),hb _ 1 hh,hb _ 2 (ht r c hr hc)]

theorem quad_first (M : RatMat 2) (Y : Vec 3) :
    (realMat (quad M)).mulVec Y 0 + (realMat (quad M)).mulVec Y 1 =
      asReal (squaring (M 0)) ⬝ᵥ Y := by
  simp [realMat,quad,squaring,asReal,functional,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem mixed_product (hl : LetterList D R A) (p : List (Fin m)) (hy : Lorentz Y) :
    let V := realMat (discrete A p)
    |(realMat (quad (discrete A p))).mulVec Y 2| ≤ 6*(V 0 0^2+V 0 1^2)*Y 0 := by
  obtain ⟨h₁,h₂⟩ := exterior_rows hl p
  simpa [realMat,quad,Matrix.mulVec,dotProduct,Fin.sum_univ_three] using
    mixed_size (b := realMat (discrete A p) 0 1) hy h₁ h₂

end PolyCircuit
end OpenLoop
end
