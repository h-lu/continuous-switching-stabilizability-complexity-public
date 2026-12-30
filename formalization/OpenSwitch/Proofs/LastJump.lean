module

public import OpenSwitch.Proofs.JumpCondition
public import OpenSwitch.Proofs.ForwardRate

/-!
Bound the distortion from the last jump through the remaining segment of a path.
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

variable {H L : ℚ} {w : List (Fin h)} {ε : ℚ} {K : ℝ} {N : ℕ}

def afterJump (A : Table m 2) (K : ℝ) (X : Vec 3) : Prop :=
  ∃ (a : ℝ) (p : List (Fin m)) (Y : Vec 3), 0 < a ∧ Lorentz Y ∧ Condition K Y ∧
    X = a • symAction (discrete A p) Y

def distortion (H : ℚ) (N : ℕ) := (2*H^2+1)*(H^2)^N

theorem distortion_one (hc : 1 ≤ H) (N : ℕ) : 1 ≤ distortion H N := by
  have hh : 1 ≤ H^2 := one_le_pow₀ hc
  exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ hh)

theorem end_condition (ha : FixedData A P) (hc : Cap P H)
    (hw : March P j w) (he : stop P j w = base P)
    (hx : Lorentz X) (hk : 0 ≤ K) (ht : Condition K X)
    (hK : K*((H:ℝ)^2)^remaining j ≤ distortion H N) :
    afterJump A (distortion H N) ((realMat (discrete (operation P) w)).mulVec X) := by
  induction w using WellFounded.induction (measure (List.length (α := Fin h))).wf generalizing j X K with
  | h w ih =>
    by_cases hj : j.val=0
    · have h₀ : j = base P := Fin.ext (hj.trans ha.2.2.2.1.2.2.1.symm)
      subst j
      obtain ⟨r,_,_,hh⟩ := full_trip ha hw he
      rw [remaining,ite_eq_left hj,pow_zero,mul_one] at hK
      have hg : 0 < (P.G:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ha.1
      rw [hh,act_real]
      exact ⟨_,_,X,by positivity,hx,ht.up hx hK,rfl⟩
    cases w with
    | nil => exact (hj ((congrArg Fin.val he).trans ha.2.2.2.1.2.2.1)).elim
    | cons s w =>
      obtain ⟨hj',hw⟩ := march_step.mp hw
      rw [disc_cons,realMat_mul,← Matrix.mulVec_mulVec]
      rw [remaining_next hj hj',pow_succ',← mul_assoc] at hK
      exact ih w (show w.length < (s::w).length by simp) hw he (tiny_step ha s X hx).1 (by positivity) (hc.condition ha s hk hx ht) hK

theorem terminal_condition (ha : FixedData A P) (hc : Cap P H) (hn : n ≤ N)
    (he : 0 < ε) (hw : Walk P j w) (ht : stop P j w = base P)
    (hx : Lorentz X) (hcond : Condition (2*(H:ℝ)^2+1) X) :
    afterJump A (distortion H N) ((realMat (value P ε j w)).mulVec X) := by
  rw [hw.value_eq ha he]
  apply end_condition ha hc hw.march ((route_end _ _ _).trans ht) hx (by positivity) hcond
  rw [distortion]; push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hc.one) (by
    unfold remaining; split <;> omega)) (by positivity)

theorem last_jump (ha : FixedData A P) (hc : Cap P H) (hn : n ≤ N)
    (hl : ∀ s j, errorMass P s j ≤ L)
    (hw : ¬ Walk P j w) (ht : stop P j w = base P) (hx : Lorentz X) :
    afterJump A (distortion H N) ((realMat (value P (fitted P L) j w)).mulVec X) := by
  have he := fitted_pos P L
  have hb : Large P (fitted P L) (price P L) := large_fit P ha _
  induction w generalizing j X with
  | nil => exact (hw (walk_nil P j)).elim
  | cons s w ih =>
    rw [value,realMat_mul,← Matrix.mulVec_mulVec]
    have hv := hb.preserves ha he (price_spec ha L).2.1.le s j hx
    by_cases hh : Walk P (P.vertex s) w
    · have hbad := not_or.mp (show ¬(j=P.vertex s ∨ NextVertex j (P.vertex s)) from
        fun h => hw (walk_step.mpr ⟨h,hh⟩))
      exact terminal_condition ha hc hn he hh ht hv
        (jump_condition ha hc hbad.1 hbad.2 (hl s j) hx)
    exact ih hh ht hv

end PolyCircuit
end OpenLoop
end
