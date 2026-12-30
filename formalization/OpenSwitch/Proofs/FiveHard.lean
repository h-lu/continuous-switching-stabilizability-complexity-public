module

public import OpenSwitch.Proofs.FiveCone
public import OpenSwitch.Proofs.LowCriterion
public import OpenSwitch.Proofs.ProjectionMean
public import OpenSwitch.Proofs.Completeness

/-!
Turn the square test into the five-dimensional reduction for every clock, excluding static
stability.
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

variable {h : ℕ} {C : Circuit n h} {f : QVec 2} {A : Table m 2} {e : ℕ}

theorem five_real (C : Circuit n h) (f : QVec 2) :
    realize (fiveTable (projections C) (squareReturn C f)) =
      appendMode (damp (realize (projections C)))
        (back 1 (asReal (rootColumn C)) (asReal (squareRow C f))) := by
  funext i
  cases i using Fin.lastCases <;> simp [realize,fiveTable,damp,back,squareReturn]

theorem square_nonstatic (hs : SquareTest A C f) (hp : pairQ (squareRow C f) (rootColumn C)=1) :
    ¬ Static (realize (fiveTable (projections C) (squareReturn C f))) := by
  rw [five_real]
  apply no_static (Nat.zero_lt_of_lt C.root.isLt) (pair_one hp)
  intro p hh t ht
  rw [mix_damp hh]
  exact damp_gain (hs.2.2.1 p hh) ht

theorem square_times (hc : JumpBounds C 1) (hs : SquareTest A C f)
    (hp : pairQ (squareRow C f) (rootColumn C)=1)
    (he : Halt e ↔ HitsRow A f) :
    TimesCorrect (realize (fiveTable (projections C) (squareReturn C f))) e := by
  rw [five_real]
  have hi := fun i => (ordinary hc i).1
  apply criterion (Nat.succ_pos _)
  · exact ⟨Fin.last h,by rw [append_last]; exact back_critical (pair_one hp)⟩
  · intro c hvalid hv
    obtain ⟨l,hl⟩ := hs.2.1.mp (he.mp hv)
    exact square_period hi hp hvalid hl
  intro hh
  apply return_obstructs (pair_one hp) zero_lt_one
  intro w hw
  have hn : ∀ l, 1 ≤ evalQ (projections C) (rootColumn C) (squareRow C f) l := by
    intro l
    exact (hs.1 l).resolve_left fun hz => hh (he.mpr (hs.2.1.mpr ⟨l,hz⟩))
  simpa using gain_lower hi hn hw

theorem square_initial (hc : JumpBounds C 1) (hf : f 1 = 1) :
    pairQ (squareRow C f) (rootColumn C)=1 := by
  rw [← initial_eval C,square_eq,eval_out,output,rootColumn,disc_nil,Matrix.mul_one,
    Matrix.mulVec_mulVec,(hc.2.2 C.root).1,Matrix.one_mulVec,← ray_start,square_ray]
  simp [pairQ,startLine,hf]

theorem five_reduction (hc : JumpBounds C 1) {v : ℕ → QVec 2}
    (hv : EffectiveVector v) (hb : ∀ e, v e 1=1 ∧ |v e 0| ≤ 1)
    (hs : ∀ e, SquareTest A C (v e)) (he : ∀ e, Halt e ↔ HitsRow A (v e)) :
    let R := fun e => squareReturn C (v e)
    VaryingReturn R ∧ CommonPolygon (fun e => fiveTable (projections C) (R e)) C.U ∧
      LowReduction (fun e => fiveTable (projections C) (R e)) := by
  have hp := fun e => square_initial hc (hb e).1
  have hr := varying zero_lt_one hv hb hp
  exact ⟨hr,common_cone hc hp,effective_five hr,fun e => ⟨(hs e).2.2.2.2.1,
    (hs e).2.2.2.2.2,square_nonstatic (hs e) (hp e),square_times hc (hs e) (hp e) (he e)⟩⟩

theorem five_source :
    CompleteNat Halt ∧
      ∃ (m n : ℕ) (P : Table m 5) (R : ℕ → RatMat 5) (U : Fin n → Embed),
        0 < m ∧ 0 < n ∧ (∀ i, Projection 3 (P i)) ∧ VaryingReturn R ∧
        CommonPolygon (fun e => fiveTable P (R e)) U ∧
        LowReduction (fun e => fiveTable P (R e)) ∧ AllClocksComplete (m+1) 5 := by
  obtain ⟨_,_,_,S,φ,ht,hφ,hg,he⟩ := Letters.letter_source
  obtain ⟨B,hb⟩ := S.equality ht
  obtain ⟨_,hc,_,hs⟩ := square_circuit hb (fun _ h => (S.row_bounds h).1)
  have hv : EffectiveVector (fun e => S.row (φ e)) := S.row_effective.comp hφ
  obtain ⟨hr,hk,hl⟩ := five_reduction hc.2.1 hv (fun e => (S.row_bounds (hg e)).2)
    (fun e => (hs _ (hg e)).2) (fun e => (he e).trans (S.hits_iff (hg e)).symm)
  exact ⟨halt_complete,_,_,_,_,_,Nat.zero_lt_of_lt (makeCircuit (S.table 0) 1
    (squareGain _ B)).root.isLt,lt_trans (by decide : 0 < 2) hc.2.1.1.1,ordinary hc.2.1,hr,hk,hl,
    low_complete (Nat.succ_pos _) (by decide) hl⟩

end PolyCircuit
end OpenLoop
end
