module

public import OpenSwitch.Proofs.DegreeReduction

/-!
Control sublevel sets of the sixth-power penalty and minimize the regularized objective.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace StrictReal
open Timed


theorem val_cont (P : Form n) : Continuous (val P) := by
  have hm (l : Word n) : Continuous (mono l) := by
    induction l with
    | nil => exact continuous_const
    | cons i l ih => exact (continuous_apply i).mul ih
  induction P with
  | nil => exact continuous_const
  | cons t P ih => exact (continuous_const.mul (hm t.2)).add ih

theorem penalty_cont : Continuous (penalty (n:=n)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 6
theorem penalty_nn (x : Point n) : 0 ≤ penalty x :=
  Finset.sum_nonneg fun _ _ => by positivity
theorem compact_penalty {b : ℝ} (hb : 0 ≤ b) :
    IsCompact {x : Point n | penalty x ≤ b} := by
  refine (isCompact_Icc (a:=fun _ : Fin n => -(1+b)) (b:=fun _ : Fin n => 1+b)).of_isClosed_subset
    (isClosed_le penalty_cont continuous_const) ?_
  have hh (x : Point n) (hx : penalty x ≤ b) (i : Fin n) : |x i| ≤ 1+b := by
    have ht : x i ^ 6 ≤ penalty x :=
      Finset.single_le_sum (f:=fun i => x i ^ 6) (fun i _ => by positivity) (Finset.mem_univ i)
    by_cases he : |x i| ≤ 1
    · linarith
    have hl := pow_le_pow_right₀ (le_of_not_ge he) (show 1 ≤ (6:ℕ) by decide)
    rw [pow_one,Even.pow_abs (by decide : Even 6)] at hl
    linarith
  intro x hx
  exact ⟨fun i => (abs_le.mp (hh x hx i)).1,fun i => (abs_le.mp (hh x hx i)).2⟩

variable {P : Form n}
def Nonneg (P : Form n) := ∀ x, 0 ≤ val P x

theorem penalty_le (h : Nonneg P) {w : ℝ} (hw : 0 ≤ w) (x : Point n) :
    penalty x ≤ objective P w x := le_add_of_nonneg_left (mul_nonneg (by positivity) (h x))

theorem minimum (h : Nonneg P) {w : ℝ} (hw : 0 ≤ w) :
    ∃ x, ∀ y, objective P w x ≤ objective P w y := by
  let b := objective P w 0
  have hz : penalty (0:Point n) ≤ b := penalty_le h hw _
  have hc : Continuous (objective P w) := (continuous_const.mul (val_cont P)).add penalty_cont
  obtain ⟨x,_,hx⟩ := (compact_penalty ((penalty_nn _).trans hz)).exists_isMinOn
    ⟨0,hz⟩ hc.continuousOn
  refine ⟨x,fun y => ?_⟩
  by_cases hy : penalty y ≤ b
  · exact hx hy
  · exact (hx hz).trans ((le_of_not_ge hy).trans (penalty_le h hw y))

theorem crossing (h : ∀ x, 0 < val P x) {k w : ℝ} (hw : 0 ≤ w)
    {a : Point n} (ha : objective P w a < k) :
    ∃ v x, w ≤ v ∧ objective P v x = k ∧ Stationary P v x := by
  let r := fun x => (k-penalty x)/(6*val P x)
  have hnn : Nonneg P := fun x => (h x).le
  have he : penalty a ≤ k := (penalty_le hnn hw a).trans ha.le
  have ht (x) : 0 < 6*val P x := mul_pos (by norm_num) (h x)
  have hc : Continuous r := (continuous_const.sub penalty_cont).div
    (continuous_const.mul (val_cont P)) (fun x => (ht x).ne')
  obtain ⟨x,hx,hm⟩ := (compact_penalty ((penalty_nn _).trans he)).exists_isMaxOn
    ⟨a,he⟩ hc.continuousOn
  have hv : w ≤ r x := by
    refine le_trans ((le_div_iff₀ (ht a)).mpr ?_) (hm he)
    unfold objective at ha; linarith
  have hg : objective P (r x) x = k := by
    unfold objective r
    linarith [div_mul_cancel₀ (k - penalty x) (ht x).ne']
  refine ⟨r x,x,hv,hg,stationary fun y => ?_⟩
  rw [hg]
  by_cases hy : penalty y ≤ k
  · have := (div_le_iff₀ (ht y)).mp (hm hy)
    unfold objective
    linarith
  · exact (le_of_not_ge hy).trans (penalty_le hnn (hw.trans hv) y)

end StrictReal
end OpenLoop
end
