module

public import OpenSwitch.Proofs.LiftFlow
/-! Positivity of lifted gains, using nonnegative invertible physical transitions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem EntryNN.gain_pos [NeZero d] {X : Mat d} {f u : Vec d} (h : EntryNN X)
    (hx : IsUnit X) (hf : ∀ i, 0 < f i) (hu : ∀ i, 0 < u i) : 0 < gain f X u := by
  have hz : X.mulVec u ≠ 0 := by
    intro he
    have hu' := Matrix.mulVec_injective_of_isUnit hx (he.trans (Matrix.mulVec_zero _).symm)
    exact (hu 0).ne' (congrFun hu' _)
  have hnn := h.vec (fun i => (hu i).le)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hf j).le (hnn j))
    ⟨i,Finset.mem_univ _,mul_pos (hf i) (lt_of_le_of_ne (hnn i) (Ne.symm hi))⟩

theorem real_mulVec (M : RatMat d) (x : QVec d) :
    (realMat M).mulVec (asReal x) = asReal (M.mulVec x) := by
  ext i
  simp [realMat,Matrix.mulVec,dotProduct,asReal]

theorem real_row (M : RatMat d) (x : QVec d) :
    Matrix.vecMul (asReal x) (realMat M) = asReal (Matrix.vecMul x M) := by
  ext i
  simp [realMat,Matrix.vecMul,dotProduct,asReal]

namespace Lift

variable {L : Table m d} {v f : QVec d} {a : ℕ} {η : ℚ} {w : Word d}

theorem changed_legal (hw : Legal (realize L) .listed .free w) (a : ℕ) (η : ℚ)
    (v f : QVec d) :
    Legal (realize (liftTable L a η v f)) .listed .free (changeBy (S d) (T d) (liftWord a w)) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  obtain ⟨ht,i,hi⟩ := hw b hb
  refine ⟨ht,i.castSucc,?_⟩
  dsimp only
  rw [hi,realize,realize,liftTable,append_cast,physical_eq,realMat_auxiliary,Rat.cast_natCast]

theorem positive {w : Word d} (hw : Legal (realize L) .listed .free w)
    (hv : ∀ j, 0 < (basisChange d).mulVec (liftedVector η v) j ∧
      0 < Matrix.vecMul (liftedVector η f) (basisChange d)⁻¹ j)
    (hm : ∀ i, StrictMetzler (realize (liftTable L a η v f) i)) :
    0 < gain (asReal (liftedVector η f)) (endpoint (liftWord a w)) (asReal (liftedVector η v)) := by
  have he := (changed_legal hw a η v f).endpoint_nn
    (fun i j k hjk => (hm i j k hjk).le)
  rw [← (pair d).gain_eq,← (pair d).end_change]
  apply he.gain_pos (endpoint_unit _)
  · intro j
    rw [T,real_row,← inv_eq]
    exact Rat.cast_pos.mpr (hv j).2
  · intro j
    rw [S,real_mulVec]
    exact Rat.cast_pos.mpr (hv j).1

theorem uniform_lift (L : Table m d) (v : QVec d) {B : ℚ} (hB : 0 < B) :
    ∃ (a₀ : ℕ) (η₀ : ℚ), 0 < a₀ ∧ 0 < η₀ ∧ ∀ (a : ℕ) (η : ℚ), a₀ ≤ a → 0 < η → η ≤ η₀ →
      ∀ f : QVec d, (∀ j, |f j| ≤ B) → PositiveLift L a η v f := by
  obtain ⟨a₀,ha₀,ha⟩ := large_shift L
  obtain ⟨η₀,hη₀,hη⟩ := small_vectors v hB
  refine ⟨a₀,η₀,ha₀,hη₀,fun a η ha' hη' hη'' f hf => ?_⟩
  have hv := hη η hη' hη'' f hf
  have hm := lift_metzler (ha a ha') hv
  exact ⟨det_ne _,hv,hm,fun _ hw => ⟨positive hw hv hm,gain_lift hw _ _ _ _⟩⟩

end Lift
end OpenLoop
end
