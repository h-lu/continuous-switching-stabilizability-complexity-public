module

public import OpenSwitch.Proofs.SignEffective
public import OpenSwitch.Proofs.LowCriterion

/-!
Establish the spectral structure, shift and two unshifted bounds for the gap construction.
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

open Hold

theorem gap_real (P : Table m 5) (v f : QVec 5) :
    realize (beforeGap P v f) =
      appendMode (damp (realize P)) (back 4 (asReal v) (asReal f)) := by
  funext i
  cases i using Fin.lastCases <;> simp [realize,beforeGap,damp,back]

theorem gap_main (P : Table m 5) (v f : QVec 5) (i : Fin m) :
    realize (shifted (-1) (beforeGap P v f)) i.castSucc = realize P i := by
  simp [realize,shifted,beforeGap]

theorem gap_return (P : Table m 5) (v f : QVec 5) :
    realize (shifted (-1) (beforeGap P v f)) (Fin.last m) =
      (4:ℝ) • outer (asReal v) (asReal f) + (-3:ℝ) • (1 : Mat 5) := by
  simp [realize,shifted,beforeGap,smul_sub]
  module

theorem gap_structure {P : Table m 5} {v f : QVec 5} (hp : ∀ i, P i * P i = P i)
    (he : pairQ f v = 1) (hu : CyclicCol (realize P) (asReal v)) (hf : CyclicRow (realize P) (asReal f)) :
    let L := realize (shifted (-1) (beforeGap P v f))
    (∀ i, IntegralDiagonal (L i)) ∧ FullLie L ∧ Irreducible L := by
  have hh := pair_one he
  constructor
  · intro i
    cases i using Fin.lastCases with
    | cast i => rw [gap_main]; exact IntegralDiagonal.idem (real_idem (hp i))
    | last =>
      rw [gap_return]
      simpa using (IntegralDiagonal.idem (outer_idem hh)).affine 4 (-3)
  · apply UnitalLie.both
    intro S h₁ hs hc
    have hl := hs (Fin.last m)
    rw [gap_return] at hl
    have hr := (S.add_mem_iff_left (S.smul_mem (-3:ℝ) h₁)).mp hl
    rw [gain_one] at hh
    exact cyclic_full hc hh ((S.smul_mem_iff (by norm_num : (4:ℝ) ≠ 0)).mp hr)
      (fun i => by rw [← gap_main P v f i]; exact hs _) hu hf

theorem gap_shift (P : Table m 5) (v f : QVec 5) (u : Control) {c : Timing} (hc : ValidClock c) :
    optimal (realize (shifted (-1) (beforeGap P v f))) u c =
      optimal (realize (beforeGap P v f)) u c + 1 := by
  rw [realize_shifted,optimal_translate_clock (Nat.succ_pos _) _ _ _ hc]
  norm_num

theorem gap_zero_bound {P : Table m 5} {v f : QVec 5} (h : pairQ f v = 1)
    {u : Control} {c : Timing} (hc : ValidClock c) (hz : FiniteZero P v f u c) :
    optimal (realize (beforeGap P v f)) u c ≤ -2 := by
  obtain ⟨w,hw,_,he⟩ := hz
  rw [gap_real] at hw ⊢
  simpa only [show -(4:ℝ)/2 = -2 by norm_num] using zero_gain_rate (Nat.succ_pos _) hc (pair_one h) (by norm_num : (0:ℝ) < 4)
    (Allowed.last _ _ u) (.inl ⟨w,hw,rfl⟩) he

theorem gap_reject {P : Table m 5} {v f : QVec 5} (hm : 0 < m)
    (hp : ∀ i, Projection 3 (P i)) (h : pairQ f v = 1)
    (hn : ∀ l, 1 ≤ evalQ P v f l) (u : Control) {c : Timing} (hc : ValidClock c) :
    optimal (realize (beforeGap P v f)) u c = 0 := by
  rw [gap_real]
  apply le_antisymm
  · let i : Fin m := ⟨0,hm⟩
    refine ((allowed_index _ u i.castSucc).optimal_le (Nat.succ_pos _) c).trans_eq ?_
    rw [append_cast]
    apply idempotent_critical (real_idem (hp i).1)
    intro he
    have hz : P i = 0 := by
      ext j k
      exact Rat.cast_eq_zero (α := ℝ) |>.mp (congrFun (congrFun he j) k)
    have hr := (hp i).2
    simp [hz] at hr
  · apply nonnegative_of_no (Nat.succ_pos _) _ hc
    apply return_obstructs (pair_one h) (by norm_num)
    intro w hw
    simpa using gain_lower (fun i => (hp i).1) hn hw

end PolyCircuit
end OpenLoop
end
