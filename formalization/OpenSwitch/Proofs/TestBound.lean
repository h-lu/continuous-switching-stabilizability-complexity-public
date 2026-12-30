module

public import OpenSwitch.Proofs.Euler

/-!
# Rational test for a fixed certificate and a fast name of its clock
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Search

def physical : Timing → ℝ
  | .free => 0
  | .dwell τ => τ
  | .grid γ _ => γ

def precision (n : ℕ) : ℚ := (1/2 : ℚ)^n

def Name (c : Timing) (z : ℕ → ℚ) : Prop :=
  ∀ n, |(z n : ℝ) - physical c| ≤ (precision n : ℝ)

theorem name_exists {c : Timing} (h : EffectiveClock c) :
    ∃ z, Computable z ∧ Name c z := by
  cases c with
  | free => exact ⟨fun _ => 0,Computable.const _,fun n => by simp [physical,precision]⟩
  | dwell τ =>
    obtain ⟨z,hz,hq⟩ := h
    exact ⟨z,EffectiveRat.iff.mp hz,fun n => by simpa [physical,precision] using hq n⟩
  | grid γ l =>
    obtain ⟨z,hz,hq⟩ := h
    exact ⟨z,EffectiveRat.iff.mp hz,fun n => by simpa [physical,precision] using hq n⟩

theorem prec_pos (n : ℕ) : 0 < (precision n : ℝ) := by simp [precision]

theorem prec_limit : Tendsto (fun n => (precision n : ℝ)) atTop (𝓝 0) := by
  simp only [precision,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {L : Table m d} {u : Control} {c : Timing} {s : Script}
  {z : ℕ → ℚ} {K q : ℕ} {a : Instr}

theorem Name.limit (hz : Name c z) :
    Tendsto (fun n => (z n : ℝ)) atTop (𝓝 (physical c)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds prec_limit
    (fun _ => norm_nonneg _) hz

def timeQ (c : Timing) (b : ℚ) (a : Span) : ℚ :=
  match c with
  | .grid _ _ => a.1*b
  | _ => a.2

def checkTime (c : Timing) (n : ℕ) (b : ℚ) (a : Span) : Prop :=
  match c with
  | .free => 0 < a.2
  | .dwell _ => b + precision n < a.2
  | .grid _ l => l ≤ a.1

theorem Name.time_valid (hz : Name c z) {x : Span} (h : checkTime c n (z n) x) :
    wellTime c x := by
  cases c with
  | free => exact h
  | grid => exact h
  | dwell τ =>
    have h₁ : (z n : ℝ) + precision n < x.2 := by
      exact_mod_cast (show z n + precision n < x.2 from h)
    have h₂ := (abs_le.mp (hz n)).1
    simp only [physical] at h₂
    change τ < _
    linarith

theorem Name.eventually_time (hz : Name c z) {x : Span} (h : wellTime c x) :
    ∀ᶠ n in atTop, checkTime c n (z n) x := by
  have hlim := hz.limit.add prec_limit
  rw [add_zero] at hlim
  cases c with
  | free => exact .of_forall fun _ => h
  | grid => exact .of_forall fun _ => h
  | dwell τ =>
    change τ < (x.2:ℝ) at h
    filter_upwards [hlim.eventually (gt_mem_nhds h)] with n hn
    exact_mod_cast (show (z n:ℝ) + precision n < x.2 from hn)

theorem Name.time_error (hz : Name c z) (x : Span) (n : ℕ) :
    |time c x - (timeQ c (z n) x : ℝ)| ≤ x.1 * (precision n : ℝ) := by
  cases c with
  | free | dwell =>
    simp only [time,timeQ,sub_self,abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (prec_pos _).le
  | grid γ l =>
    rw [time,timeQ,Rat.cast_mul,Rat.cast_natCast,← mul_sub,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hz n) (Nat.cast_nonneg _)

def loadQ (c : Timing) (b : ℚ) (x : Span) (B : RatMat d) : ℚ :=
  (|timeQ c b x| + x.1) * sizeQ B

def eulerQ (c : Timing) (n : ℕ) (b : ℚ) (x : Span) (B : RatMat d) : RatMat d :=
  (1 + (timeQ c b x / n) • B)^n

def localErr (K n : ℕ) : ℚ := (K:ℚ)^2/n + K * precision n

def Enclosed (L : Table m d) (u : Control) (c : Timing) (b : ℚ) (K : ℕ) (s : Script) : Prop :=
  ∀ a ∈ s, loadQ c b a.1 (generator L u a.2) ≤ K

def approxQ (L : Table m d) (u : Control) (c : Timing) (n : ℕ) (b : ℚ)
    (s : Script) : RatMat d :=
  s.foldr (fun a Y => Y * eulerQ c n b a.1 (generator L u a.2)) 1

def budget (K n l q : ℕ) : ℚ :=
  (q * (l * localErr K n)) * (((3:ℚ)^K)^l)^q

def Small (L : Table m d) (u : Control) (c : Timing) (n : ℕ) (b : ℚ)
    (s : Script) (K q : ℕ) : Prop :=
  sizeQ (approxQ L u c n b s ^ q) + budget K n s.length q < 1

theorem Name.uniform_load (hz : Name c z) (L : Table m d) (u : Control) (s : Script) :
    ∃ K, ∀ n, Enclosed L u c (z n) K s := by
  have h (a : Instr) : ∃ K : ℕ, ∀ n,
      loadQ c (z n) a.1 (generator L u a.2) ≤ K := by
    have ht : Tendsto (fun n => (loadQ c (z n) a.1 (generator L u a.2) : ℝ))
        atTop (𝓝 ((|time c a.1| + a.1.1) * mass (realMat (generator L u a.2)))) := by
      have hlim : Tendsto (fun n => (timeQ c (z n) a.1 : ℝ)) atTop (𝓝 (time c a.1)) := by
        cases c with
        | dwell | free => simp [timeQ,time]
        | grid γ l =>
          simp only [timeQ,time,Rat.cast_mul,Rat.cast_natCast]
          exact hz.limit.const_mul _
      simp only [loadQ,Rat.cast_mul,Rat.cast_add,Rat.cast_abs,Rat.cast_natCast,cast_sizeQ]
      exact (hlim.abs.add_const _).mul_const _
    obtain ⟨C,hC⟩ := ht.isBoundedUnder_le.bddAbove_range
    obtain ⟨k,hk⟩ := exists_nat_ge C
    exact ⟨k,fun n => by exact_mod_cast (hC (mem_range_self n)).trans hk⟩
  induction s with
  | nil => exact ⟨0,by simp [Enclosed]⟩
  | cons a s ih =>
    obtain ⟨i,hi⟩ := h a
    obtain ⟨j,hj⟩ := ih
    refine ⟨max i j,fun n b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (hi n).trans (by exact_mod_cast le_max_left i j)
    · exact (hj n b hb).trans (by exact_mod_cast le_max_right i j)


theorem budget_limit (K l q : ℕ) :
    Tendsto (fun n => (budget K n l q : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (K:ℝ)^2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h' := (((h.add (prec_limit.const_mul (K:ℝ))).const_mul (l:ℝ)).const_mul (q:ℝ)).mul_const
    ((((3:ℝ)^K)^l)^q)
  simpa [budget,localErr] using h'

variable [NeZero d]

theorem Name.hold_bound (hz : Name c z) (x : Span) (B : RatMat d) (hn : 0 < n)
    (hK : loadQ c (z n) x B ≤ K) :
    Estimate (flow (realMat B) (time c x)) (realMat (eulerQ c n (z n) x B))
      ((3:ℝ)^K) (localErr K n : ℝ) := by
  have hk : (|((timeQ c (z n) x):ℝ)| + x.1) * mass (realMat B) ≤ (K:ℝ) := by
    simpa [loadQ] using (Rat.cast_le (K := ℝ)).mpr hK
  have hk' := (mul_le_mul_of_nonneg_left (norm_le_mass (realMat B))
    (by positivity : 0 ≤ |((timeQ c (z n) x):ℝ)| + x.1)).trans hk
  have h₁ := hz.time_error x n
  have h₂ : (precision n : ℝ) ≤ 1 := by
    simp only [precision,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have ht : |time c x| ≤ |(timeQ c (z n) x : ℝ)| + x.1 := by
    have he := h₁.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂)
    have ht' := norm_le_norm_sub_add (time c x) (timeQ c (z n) x : ℝ)
    simp only [Real.norm_eq_abs] at ht'
    linarith
  have hX : ‖time c x • realMat B‖ ≤ (K:ℝ) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans hk'
  have hY : ‖(timeQ c (z n) x : ℝ) • realMat B‖ ≤ (K:ℝ) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (norm_nonneg _)).trans hk'
  have hXY : ‖time c x • realMat B - (timeQ c (z n) x : ℝ) • realMat B‖ ≤
      (K:ℝ)*precision n := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (abs_nonneg _)) (norm_nonneg _)).trans hk') (prec_pos _).le
  have he := euler_estimate hX hY hXY hn
  have he' : Real.exp (K:ℝ) ≤ (3:ℝ)^K := by
    simpa [Real.exp_nat_mul] using
      (show Real.exp ((K:ℝ)*1) ≤ (3:ℝ)^K from by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le K)
  rw [eulerQ,realMat_pow,realMat_add,realMat_one,realMat_smul,Rat.cast_div,Rat.cast_natCast,
    div_eq_inv_mul,← smul_smul]
  have hd : (localErr K n : ℝ) = (K:ℝ)^2/n + K*precision n := by simp [localErr]
  rw [hd]
  exact ⟨he.bound.trans he',he.approx.trans he',he.error.trans
    (mul_le_mul_of_nonneg_left he' (add_nonneg (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (prec_pos _).le)))⟩

theorem Name.word_bound (hz : Name c z) (hn : 0 < n)
    (hK : Enclosed L u c (z n) K s) :
    Estimate (endpoint (word L u c s)) (realMat (approxQ L u c n (z n) s))
      (((3:ℝ)^K)^s.length) (s.length*(localErr K n:ℝ)) := by
  induction s with
  | nil => simpa [word,approxQ] using (Estimate.one (d := d))
  | cons a s ih =>
    have h := (ih (fun b hb => hK b (List.mem_cons_of_mem _ hb))).mul
      (hz.hold_bound a.1 _ hn (hK a (List.mem_cons_self ..)))
    simp only [word,List.map_cons,endpoint_cons,approxQ,List.foldr_cons,realMat_mul,
      List.length_cons,pow_succ,Nat.cast_succ,add_mul,one_mul] at h ⊢
    exact h

theorem Name.error (hz : Name c z) (hn : 0 < n)
    (hK : Enclosed L u c (z n) K s) (q : ℕ) :
    ‖endpoint (word L u c s)^q - realMat (approxQ L u c n (z n) s ^ q)‖ ≤
      (budget K n s.length q : ℝ) := by
  simpa [budget] using ((hz.word_bound hn hK).pow q).error

theorem Name.sound (hz : Name c z) (hn : 0 < n) (hq : 0 < q)
    (hK : Enclosed L u c (z n) K s) (h : Small L u c n (z n) s K q) :
    radius (endpoint (word L u c s)) < 1 := by
  refine radius_lt_one_iff.mpr ⟨q,hq,?_⟩
  have h' := (Rat.cast_lt (K := ℝ)).mpr h
  rw [Rat.cast_add,Rat.cast_one,cast_sizeQ,add_comm] at h'
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_le_add (hz.error hn hK q)
    (norm_le_mass _)).trans_lt h')

theorem Name.complete (hz : Name c z) (h : radius (endpoint (word L u c s)) < 1) :
    ∃ K q : ℕ, 0 < q ∧ ∀ᶠ n in atTop, Enclosed L u c (z n) K s ∧ Small L u c n (z n) s K q := by
  obtain ⟨K,hK⟩ := hz.uniform_load L u s
  obtain ⟨q,hq,hsmall⟩ := mass_power h
  let Y (n : ℕ) := realMat (approxQ L u c n (z n) s ^ q)
  have ht : Tendsto Y atTop (𝓝 (endpoint (word L u c s)^q)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (budget_limit K s.length q) (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_sub_rev]
    exact hz.error hn (hK n) q
  have ht' := ((continuous_mass.tendsto _).comp ht).add (budget_limit K s.length q)
  rw [add_zero] at ht'
  refine ⟨K,q,hq,?_⟩
  filter_upwards [ht'.eventually (gt_mem_nhds hsmall)] with n hn
  refine ⟨hK n,(Rat.cast_lt (K := ℝ)).mp ?_⟩
  rw [Rat.cast_add,cast_sizeQ,Rat.cast_one]
  exact hn

end Search
end OpenLoop
end
