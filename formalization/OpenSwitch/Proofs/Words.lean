module

public import OpenSwitch.Proofs.Fundamental
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Physical holds and chronological words

The coefficient at a cut belongs to the next hold. Integrals and the
differential equation are unaffected by that convention.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {A : Signal d} {F : ℝ → Signal d} {L : Family m d} {w v : Word d}
  {u : Control} {c : Timing} {K s t : ℝ} {a : ℝ × Mat d}

@[simp] theorem elapsed_nil : elapsed ([] : Word d) = 0 := rfl

@[simp] theorem elapsed_cons (a : ℝ × Mat d) (w : Word d) :
    elapsed (a :: w) = a.1 + elapsed w := by simp [elapsed]

@[simp] theorem elapsed_append (v w : Word d) : elapsed (v ++ w) = elapsed v + elapsed w := by
  simp [elapsed]

@[simp] theorem endpoint_nil : endpoint ([] : Word d) = 1 := rfl

@[simp] theorem endpoint_cons (a : ℝ × Mat d) (w : Word d) :
    endpoint (a :: w) = endpoint w * flow a.2 a.1 := by simp [endpoint]

@[simp] theorem endpoint_append (v w : Word d) : endpoint (v ++ w) = endpoint w * endpoint v := by
  simp [endpoint]

@[simp] theorem legal_nil : Legal L u c [] := by simp [Legal]

@[simp] theorem legal_cons : Legal L u c (a :: w) ↔
    (Duration c a.1 ∧ Allowed L u a.2) ∧ Legal L u c w := by simp [Legal]

@[simp] theorem legal_append : Legal L u c (v ++ w) ↔ Legal L u c v ∧ Legal L u c w := by
  simp only [Legal, List.mem_append, or_imp, forall_and]
  tauto

theorem Legal.free (hw : Legal L u c w) : Legal L u .free w :=
  fun a h => ⟨⟨(hw a h).1.1,trivial⟩,(hw a h).2⟩

theorem Legal.hull (hw : Legal L u c w) : Legal L .hull c w :=
  fun a h => ⟨(hw a h).1,(hw a h).2.hull⟩

theorem Legal.nonneg (hw : Legal L u c w) : 0 ≤ elapsed w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [elapsed_cons]
    obtain ⟨ha,hw⟩ := legal_cons.mp hw
    exact add_nonneg ha.1.1.le (ih hw)

theorem Legal.pos (hw : Legal L u c w) (hne : w ≠ []) : 0 < elapsed w := by
  cases w with
  | nil => contradiction
  | cons a w =>
    obtain ⟨ha,h⟩ := legal_cons.mp hw
    exact elapsed_cons a w ▸ add_pos_of_pos_of_nonneg ha.1.1 h.nonneg

theorem Duration.exists_gt (hc : ValidClock c) (T : ℝ) : ∃ t, T < t ∧ Duration c t := by
  cases c with
  | free => exact ⟨max T 0 + 1, by linarith [le_max_left T 0],
      by linarith [le_max_right T 0], trivial⟩
  | dwell τ =>
    change 0 < τ at hc
    exact ⟨max T τ + 1, by linarith [le_max_left T τ], by linarith [le_max_right T τ],
      show τ ≤ _ by linarith [le_max_right T τ]⟩
  | grid γ h =>
    obtain ⟨hg,hh⟩ := (show 0 < γ ∧ 1 ≤ h from hc)
    obtain ⟨n,hn⟩ := exists_nat_gt (T / γ)
    have hn' : 0 < (↑(n+h) : ℝ) := by exact_mod_cast Nat.add_pos_right n (by omega : 0 < h)
    exact ⟨(↑(n+h) : ℝ) * γ, (div_lt_iff₀ hg).mp (hn.trans_le (by simp)),
      mul_pos hn' hg, n+h, by omega, rfl⟩

@[simp] theorem plays_nil : Plays A s [] := fun i => Fin.elim0 i

theorem plays_cons : Plays A s (a :: w) ↔
    (∀ r : ℝ, 0 ≤ r → r < a.1 → A (s+r) = a.2) ∧ Plays A (s+a.1) w := by
  constructor
  · intro h
    constructor
    · intro r hr hr'
      simpa using h ⟨0,by simp⟩ r hr hr'
    · intro i r hr hr'
      simpa [Fin.val_succ, List.take_succ_cons, add_assoc] using h i.succ r hr hr'
  · rintro ⟨h,h'⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h
    · simpa [Fin.val_succ, List.take_succ_cons, add_assoc] using h' j

theorem plays_append : Plays A s (v ++ w) ↔ Plays A s v ∧ Plays A (s+elapsed v) w := by
  induction v generalizing s with
  | nil => simp
  | cons a v ih => simp only [List.cons_append, plays_cons, ih, elapsed_cons, and_assoc, add_assoc]

@[simp] theorem flow_zero (B : Mat d) : flow B 0 = 1 := by simp [flow]

theorem flow_deriv (B : Mat d) (r : ℝ) : HasDerivAt (flow B) (B * flow B r) r :=
  hasDerivAt_exp_smul_const' B r

theorem flow_contDiff (B : Mat d) : ContDiff ℝ 1 (flow B) := by
  have h : Differentiable ℝ (flow B) := fun r => (flow_deriv B r).differentiableAt
  apply contDiff_one_iff_deriv.mpr
  refine ⟨h, ?_⟩
  rw [show deriv (flow B) = (fun r => B * flow B r) from funext fun r => (flow_deriv B r).deriv]
  exact continuous_const.mul h.continuous

theorem flow_add (B : Mat d) (s t : ℝ) : flow B (s+t) = flow B s * flow B t := by
  unfold flow
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl B).smul_left s).smul_right t

theorem flow_unit (B : Mat d) (t : ℝ) : IsUnit (flow B t) :=
  Matrix.isUnit_exp _

theorem endpoint_unit (w : Word d) : IsUnit (endpoint w) := by
  induction w with
  | nil => exact isUnit_one
  | cons a w ih =>
    rw [endpoint_cons]
    exact ih.mul (flow_unit _ _)

theorem const_matrixOn (B : Mat d) (s t : ℝ)
    (h : ∀ r ∈ Ioo s t, A r = B) : MatrixOn A (fun r => flow B (r-s)) s t := by
  refine ⟨((flow_contDiff B).comp (contDiff_id.sub contDiff_const)).contDiffOn.absolutelyContinuousOnInterval,
    ?_⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [h r hr]
  simpa [Function.comp_def] using
    (flow_deriv B (r-s)).scomp r ((hasDerivAt_id' r).sub_const s)

theorem Fundamental.hold (hf : Fundamental A F) (ha : Coeff A K) (hs : 0 ≤ s)
    (hst : s ≤ t) (B : Mat d) (h : ∀ r ∈ Ioo s t, A r = B) : F s t = flow B (t-s) :=
  hf.local_eq ha hs hst (const_matrixOn B s t h) (by simp)

/-- The first-order term of the chronological product. -/
def firstOrder (w : Word d) : Mat d := (w.map (fun p => p.1 • p.2)).sum

@[simp] theorem firstOrder_nil : firstOrder ([] : Word d) = 0 := rfl

@[simp] theorem firstOrder_cons (a : ℝ × Mat d) (w : Word d) :
    firstOrder (a :: w) = a.1 • a.2 + firstOrder w := by simp [firstOrder]

@[simp] theorem firstOrder_append (v w : Word d) :
    firstOrder (v ++ w) = firstOrder v + firstOrder w := by simp [firstOrder]

theorem Plays.on_head (hp : Plays A s (a :: w)) (r : ℝ) (hr : r ∈ Ico s (s + a.1)) :
    A r = a.2 := by
  simpa using (plays_cons.mp hp).1 (r - s) (sub_nonneg.mpr hr.1) (by linarith [hr.2])

theorem Fundamental.word (hf : Fundamental A F) (ha : Coeff A K)
    (hs : 0 ≤ s) (hw : Legal L u c w) (hp : Plays A s w) :
    F s (s+elapsed w) = endpoint w := by
  induction w generalizing s with
  | nil => simpa using hf.self hs
  | cons a w ih =>
    obtain ⟨ha',hw'⟩ := legal_cons.mp hw
    have h₁ := le_add_of_nonneg_right (a := s) ha'.1.1.le
    have h₂ := le_add_of_nonneg_right (a := s + a.1) hw'.nonneg
    have hB := hf.hold ha hs h₁ a.2 (fun r hr => hp.on_head r ⟨hr.1.le, hr.2⟩)
    rw [add_sub_cancel_left] at hB
    rw [elapsed_cons, ← add_assoc, hf.comp hs h₁ h₂, hB,
      ih (hs.trans h₁) hw' (plays_cons.mp hp).2, endpoint_cons]

theorem Plays.integral (hp : Plays A s w) (ha : Coeff A K)
    (hs : 0 ≤ s) (hw : Legal L u c w) :
    (∫ r in s..s+elapsed w, A r) = firstOrder w := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha',hw'⟩ := legal_cons.mp hw
    have h₁ := le_add_of_nonneg_right (a := s) ha'.1.1.le
    have h₂ := le_add_of_nonneg_right (a := s + a.1) hw'.nonneg
    have hB : (∫ r in s..s+a.1, A r) = a.1 • a.2 := by
      rw [intervalIntegral.integral_of_le h₁, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        setIntegral_congr_fun measurableSet_Ioo
          (show EqOn A (fun _ => a.2) (Ioo s (s+a.1)) from
            fun r hr => hp.on_head r ⟨hr.1.le,hr.2⟩)]
      simp [Real.volume_real_Ioo, ha'.1.1.le]
    rw [elapsed_cons, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
      (ha.integrable hs h₁) (ha.integrable (hs.trans h₁) h₂), hB,
      ih (plays_cons.mp hp).2 (hs.trans h₁) hw', firstOrder_cons]

end OpenLoop
end
