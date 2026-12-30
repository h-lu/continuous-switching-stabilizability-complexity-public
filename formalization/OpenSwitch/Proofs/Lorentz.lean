module

public import OpenSwitch.Proofs.Optional

/-!
Control the time coordinate and the distance to the boundary of the three-dimensional Lorentz
cone.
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

abbrev rad (X : Vec 3) := Real.sqrt (X 1^2+X 2^2)
abbrev timeVec : Vec 3 := ![1,0,0]
variable {a b : ℝ}

theorem rad_nonneg (X : Vec 3) : 0 ≤ rad X := Real.sqrt_nonneg _
theorem rad_sq (X : Vec 3) : rad X ^ 2 = X 1^2+X 2^2 := Real.sq_sqrt (by positivity)
theorem rad_eq (X : Vec 3) : rad X = ‖euclid 2 ![X 1,X 2]‖ := by
  simp [length₂,Fin.sum_univ_two,rad]

theorem rad_add (X Y : Vec 3) : rad (X+Y) ≤ rad X + rad Y := by
  rw [rad_eq,rad_eq,rad_eq,show ![(X+Y) 1,(X+Y) 2] = ![X 1,X 2] + ![Y 1,Y 2] by
    ext i; fin_cases i <;> rfl,map_add]
  exact norm_add_le _ _

theorem rad_smul (a : ℝ) (X : Vec 3) : rad (a • X) = |a| * rad X := by
  rw [rad_eq,rad_eq,show ![(a • X) 1,(a • X) 2] = a • ![X 1,X 2] by
    ext i; fin_cases i <;> rfl,map_smul,norm_smul,Real.norm_eq_abs]

theorem least_smul (ha : 0 ≤ a) (X : Vec 3) : leastValue (a • X) = a*leastValue X := by
  change a*X 0-rad (a • X) = a*(X 0-rad X)
  rw [rad_smul,abs_of_nonneg ha,mul_sub]

theorem least_add (X Y : Vec 3) :
    leastValue X+leastValue Y ≤ leastValue (X+Y) := by
  change X 0-rad X + (Y 0-rad Y) ≤ X 0+Y 0-rad (X+Y)
  linarith [rad_add X Y]

theorem least_le (X : Vec 3) : leastValue X ≤ X 0 := sub_le_self _ (rad_nonneg _)

theorem lor_iff : Lorentz X ↔ 0 ≤ leastValue X := (sub_nonneg).symm
theorem lor_time (h : Lorentz X) : 0 ≤ X 0 := (rad_nonneg _).trans h
theorem lor_quad : Lorentz X ↔ 0 ≤ X 0 ∧ 0 ≤ X 0^2-X 1^2-X 2^2 := by
  rw [Lorentz,Real.sqrt_le_iff]
  constructor <;> rintro ⟨h,t⟩ <;> exact ⟨h,by linarith⟩

theorem lor_add (h : Lorentz X) (g : Lorentz Y) : Lorentz (X+Y) :=
  lor_iff.mpr ((add_nonneg (lor_iff.mp h) (lor_iff.mp g)).trans (least_add X Y))

theorem lor_smul (ha : 0 ≤ a) (h : Lorentz X) : Lorentz (a • X) :=
  lor_iff.mpr (by rw [least_smul ha]; exact mul_nonneg ha (lor_iff.mp h))

@[simp] theorem lor_zero : Lorentz 0 := by simp [Lorentz]

theorem lor_sum {I : Type} {s : Finset I} {f : I → Vec 3} (h : ∀ i ∈ s, Lorentz (f i)) :
    Lorentz (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lor_add (h _ (Finset.mem_insert_self _ _)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem lor_bound (h : Lorentz X) (i : Fin 3) : |X i| ≤ X 0 := by
  have hq := lor_quad.mp h
  have hm (a : ℝ) (ha : a^2 ≤ X 0^2) : |a| ≤ X 0 := by
    nlinarith [sq_abs a,hq.1,abs_nonneg a]
  fin_cases i
  · exact le_of_eq (abs_of_nonneg hq.1)
  · exact hm (X 1) (by linarith [hq.2,sq_nonneg (X 2)])
  · exact hm (X 2) (by linarith [hq.2,sq_nonneg (X 1)])

theorem lor_ne (h : Lorentz X) (hn : X ≠ 0) : 0 < X 0 := by
  by_contra! hh
  exact hn (funext fun i => abs_nonpos_iff.mp ((lor_bound h i).trans hh))

theorem least_cancel (X : Vec 3) (a : ℝ) :
    Lorentz (X-a • timeVec) ↔ a ≤ leastValue X := by
  simp only [Lorentz,leastValue,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change Real.sqrt ((X 1-a*0)^2+(X 2-a*0)^2) ≤ X 0-a*1 ↔ _
  simp; constructor <;> intro h <;> linarith

theorem least_continuous : Continuous leastValue := by unfold leastValue; fun_prop

theorem lor_closed : IsClosed {X | Lorentz X} :=
  isClosed_le (by unfold rad; fun_prop : Continuous rad) (continuous_apply _)

theorem lor_stored : Lorentz (asReal storedStart) := by
  rw [lor_quad]; norm_num [asReal,storedStart]

end PolyCircuit
end OpenLoop
end
