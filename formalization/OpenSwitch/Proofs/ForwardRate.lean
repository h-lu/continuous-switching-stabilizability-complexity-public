module

public import OpenSwitch.Proofs.EdgeCap
public import OpenSwitch.Proofs.ReverseTrips

/-!
Bound forward products, obtain growth on complete circuits and control the effect of reversed
motion.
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

variable {H K : ℝ} {w : List (Fin h)} {ε : ℚ}

theorem Cap.hold (hc : Cap P H) (ha : FixedData A P) (s : Fin h) (hx : Lorentz X) :
    let Y := (realMat (operation P s)).mulVec X
    Y 0 ≤ H*X 0 ∧ leastValue X ≤ H*leastValue Y := by
  obtain ⟨v,θ,hv,ht,he⟩ := boost_slot ha s
  have hf : 1 ≤ (factor P s:ℝ) := by exact_mod_cast factor_ge ha s
  have hf' := zero_le_one.trans hf
  have hp := zero_lt_one.trans_le hc.one
  obtain ⟨hu,hb⟩ := hc.upper s he ha
  dsimp only [operation]
  rw [realMat_smul,he,Matrix.smul_mulVec]
  constructor
  · have h₁ := (abs_le.mp (dot_bound hv hx)).2
    have h₂ : ((boost v θ).mulVec X) 0 ≤ Real.exp θ*X 0 := by
      rw [boost_vec,show Real.exp θ = Real.cosh θ + Real.sinh θ by rw [Real.cosh_eq,Real.sinh_eq]; ring]
      change Real.cosh θ * X 0 + Real.sinh θ * dot v X ≤ _
      linarith [mul_le_mul_of_nonneg_left h₁ (Real.sinh_pos_iff.mpr ht).le]
    rw [Pi.smul_apply,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left h₂ hf').trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (lor_time hx))
  · have hl := boost_least hv ht hx
    rw [Real.exp_neg,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _),mul_comm] at hl
    rw [least_smul hf',← mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_right (hb.trans (le_mul_of_one_le_right hp.le hf))
      (lor_iff.mp (boost_lor hv ht hx)))

theorem Cap.condition (hc : Cap P H) (ha : FixedData A P) (s : Fin h)
    (hk : 0 ≤ K) (hx : Lorentz X) (ht : Condition K X) :
    Condition (K * H^2) ((realMat (operation P s)).mulVec X) := by
  obtain ⟨h₁,h₂⟩ := hc.hold ha s hx
  exact h₁.trans ((mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_left h₂ hk)) (zero_le_one.trans hc.one)).trans_eq (by ring))

theorem Cap.upper_word (hc : Cap P H) (ha : FixedData A P) (w : List (Fin h)) (hx : Lorentz X) :
    (realMat (discrete (operation P) w)).mulVec X 0 ≤ H^w.length * X 0 := by
  have hp := zero_lt_one.trans_le hc.one
  induction w generalizing X with
  | nil => simp
  | cons s w ih =>
    rw [disc_cons,realMat_mul,← Matrix.mulVec_mulVec,List.length_cons,pow_succ,mul_assoc]
    exact (ih (tiny_step ha s X hx).1).trans
      (mul_le_mul_of_nonneg_left (hc.hold ha s hx).1 (by positivity))

theorem closed_increase (ha : FixedData A P) (hd : Doubles A P.G)
    (hw : March P (base P) w) (he : stop P (base P) w = base P) :
    Expands (realMat (discrete (operation P) w)) 1 := by
  induction w using WellFounded.induction (measure (List.length (α := Fin h))).wf with
  | h w ih =>
    have hs := ha.2.2.2.1
    rcases closed_length hs hw he with rfl|hl
    · simpa using one_expands
    obtain ⟨u,z,rfl,hu,hz,hlt⟩ := split_lap hs hw hl
    rw [stop_append,hu.end_eq hs] at he
    rw [disc_append,realMat_mul]
    exact ((ih z hlt hz he).mul (lap_expands ha hd hu) zero_le_one).mono (by norm_num)

theorem pre_increase (ha : FixedData A P) (hd : Doubles A P.G)
    (hw : March P P.pre w) (he : stop P P.pre w = base P) :
    asReal storedStart 0 ≤ (realMat (discrete (operation P) w)).mulVec (asReal (beforeStart P)) 0 := by
  have hs := ha.2.2.2.1
  cases w with
  | nil => exact (pre_ne hs he).elim
  | cons s w =>
    obtain ⟨hj,hh⟩ := march_step.mp hw
    have hv : P.vertex s = base P := (next_iff.mp hj).trans (next_iff.mp (pre_base hs)).symm
    have hr := root_unique hs ((congrArg Fin.val hv).trans hs.2.2.1)
    subst s
    rw [beforeStart,← real_mulVec,disc_cons,Matrix.mulVec_mulVec,← realMat_mul,
      mul_assoc,root_right ha,mul_one]
    simpa using (closed_increase ha hd hh he _ lor_stored).2.1

theorem reverse_rate (ha : FixedData A P) (hh : 1 ≤ H) (hb : Large P ε H)
    (hw : Backwards P j w) (hx : Lorentz X) (hp : 0 < (route P j w).length) :
    H^(route P j w).length * X 0 ≤ leastValue ((realMat (value P ε j w)).mulVec X) := by
  have hn := ha.2.2.2.1.1
  have ht := zero_lt_one.trans_le hh
  induction w generalizing j X with
  | nil => simp [route] at hp
  | cons s w ih =>
    rw [Backwards,List.map_cons,List.isChain_cons_cons] at hw
    rw [route] at hp ⊢
    rw [value,realMat_mul,← Matrix.mulVec_mulVec]
    by_cases hj : j=P.vertex s
    · rw [ite_eq_left hj] at hp ⊢
      rw [hj,crossRead,stay ha,realMat_one,Matrix.one_mulVec]
      exact ih hw.2 hx hp
    rw [ite_eq_right hj,List.length_cons,pow_succ,mul_assoc]
    have hj' : ¬NextVertex j (P.vertex s) :=
      fun h => next_irrev hn h (hw.1.resolve_left (Ne.symm hj))
    have hl := hb s j hj hj' X hx
    have hv := (jump_step ht hb hj hj' X hx).1
    by_cases heq : route P (P.vertex s) w = []
    · rw [heq,List.length_nil,pow_zero,one_mul,value_route ha ε (P.vertex s) w,heq]
      simpa [value] using hl
    exact (mul_le_mul_of_nonneg_left (hl.trans (least_le _)) (by positivity)).trans
      (ih hw.2 hv (List.length_pos_of_ne_nil heq))

end PolyCircuit
end OpenLoop
end
