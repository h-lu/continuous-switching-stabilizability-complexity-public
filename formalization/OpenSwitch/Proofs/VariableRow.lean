module

public import OpenSwitch.Proofs.Effective
public import OpenSwitch.Proofs.ReturnSuccess
public import OpenSwitch.Proofs.Realization
/-! A uniformly bounded row, depending effectively on the input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

def magnitude (v : QVec d) : ℚ := 1 + ∑ i, |v i|

def shrink (v : QVec d) := (magnitude v)⁻¹ • v

theorem magnitude_pos (v : QVec d) : 0 < magnitude v :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem shrink_bound (v : QVec d) (j : Fin d) : |shrink v j| ≤ 1 := by
  rw [shrink,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr (magnitude_pos _)),
    inv_mul_le_iff₀ (magnitude_pos _),mul_one]
  exact (Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)

theorem shrink_effective {v : ℕ → QVec d} (h : EffectiveVector v) :
    EffectiveVector (fun e => shrink (v e)) := by
  have hv := EffectiveVector.iff.mp h
  have hs : Computable fun e => magnitude (v e) :=
    Primrec.rat_add.to_comp.comp (Computable.const 1)
      (comp_sum _ (f := fun e i => |v e i|) (fun i _ => Primrec.rat_abs.to_comp.comp (hv i)))
  exact EffectiveVector.iff.mpr fun i =>
    Primrec.rat_mul.to_comp.comp (Primrec.rat_inv.to_comp.comp hs) (hv i)

theorem shrink_zero {v f : QVec d} (h : pairQ f v = 0) : pairQ (shrink f) v = 0 := by
  simp only [pairQ,shrink,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  exact mul_eq_zero_of_right _ h

theorem gain_shrink (v f : QVec d) (X : Mat d) :
    gain (asReal (shrink f)) X (asReal v) =
      (magnitude f:ℝ)⁻¹ * gain (asReal f) X (asReal v) := by
  simp [gain,asReal,shrink,Finset.mul_sum,mul_assoc]

theorem Commuting.weights {L : Family m d} {w : Word d} (hc : Commuting L)
    (hw : Legal L .listed .free w) :
    ∃ t : Vec m, (∀ i, 0 ≤ t i) ∧ endpoint w = NormedSpace.exp (mix L t) := by
  by_cases he : w = []
  · exact ⟨0,fun i => le_rfl,by simp [he,mix]⟩
  obtain ⟨p,hp,he'⟩ := hc.one_hold (by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ he
    obtain ⟨i,_⟩ := (hw a ha).2
    exact Nat.zero_lt_of_lt i.isLt) hw (hw.pos he)
  refine ⟨elapsed w • p,fun i => mul_nonneg hw.nonneg (hp.1 i),?_⟩
  rw [he',flow]
  simp [mix,Finset.smul_sum,smul_smul]

theorem duration_mono {c : Timing} {s t : ℝ}
    (hc : ContinuousClock c) (hs : Duration c s) (ht : s ≤ t) : Duration c t := by
  refine ⟨hs.1.trans_le ht,?_⟩
  cases c with
  | free => trivial
  | dwell τ => exact le_trans hs.2 ht
  | grid _ _ => exact False.elim hc

theorem GoodPeriod.free {L : Family m d} {c : Timing} {u : Control} {w : Word d}
    [NeZero d] (hw : GoodPeriod L u c w) : GoodPeriod L u .free w :=
  (hw.1.free.period_iff hw.pos).mpr hw.radius_lt

end OpenLoop
end
