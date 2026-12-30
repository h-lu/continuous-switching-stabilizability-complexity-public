module

public import OpenSwitch.Proofs.CertifiedRow
public import OpenSwitch.Proofs.LiftChoice
public import OpenSwitch.Proofs.Completeness
/-! One effective list works simultaneously for all continuous clocks and bounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem TwoHolds.pieces {L : Table m d} {C : RatMat d} {c : Timing} {k : ℕ}
    (h : TwoHolds (realize L) (realMat C) c) (hk : 2 ≤ k) :
    Pieces (realize (appendMode L C)) .hull c k := by
  obtain ⟨p,s,t,hp,h⟩ := h
  rw [realize_append]
  exact ⟨_,h,hk⟩

theorem Pieces.free [NeZero d] {L : Family m d} {c : Timing} {u : Control} {k : ℕ}
    (h : Pieces L u c k) : Stable L u .free := by
  obtain ⟨w,hw,_⟩ := h
  exact hw.free.stable

/- The frozen TwoReduction puts the implication on the left of the equivalence.
The following auxiliary proposition records exactly the paper's quantifier grouping.
It is kept separate from the frozen target, which fails at k = 0. -/
def PaperTwoReduction (D : Table m d) (C : ℕ → RatMat d) : Prop :=
  Commuting (realize D) ∧ EffectiveTable (fun e => appendMode D (C e)) ∧
  ∀ e,
    let L := realize (appendMode D (C e))
    CriticalMetzler L ∧
      (∀ u, Halt e ↔ Stable L u .free) ∧
      ∀ c, ValidClock c → ContinuousClock c →
        (Halt e → TwoHolds (realize D) (realMat (C e)) c) ∧
        ∀ k : ℕ, 2 ≤ k → (Halt e ↔ Pieces L .hull c k)

open Lift in
theorem two_reduction : ∃ (m d : ℕ) (D : Table m d) (C : ℕ → RatMat d),
    0 < m ∧ 0 < d ∧ PaperTwoReduction D C := by
  obtain ⟨m,d,L,v,f,hm,_,hf,hc,hs,h⟩ := Coefficient.sign_instance
  obtain ⟨a,η,_,hη,hl⟩ := uniform_lift L v (B := 1) zero_lt_one
  let F := fun e => shrink (f e)
  have hF := shrink_effective hf
  refine ⟨m,d+1,modes L a,fun e => reset η v (F e),hm,Nat.succ_pos _,modes_commuting hc a,
    reset_effective L a η v hF,fun e => ?_⟩
  have hl' := hl a η le_rfl hη le_rfl (F e) (shrink_bound (f e))
  have h0 : pairQ (F e) v = 0 := shrink_zero (h e).1
  have hp : 0 < (magnitude (f e):ℝ)⁻¹ := inv_pos.mpr (Rat.cast_pos.mpr (magnitude_pos _))
  have yes (c : Timing) (hvalid : ValidClock c) (hcont : ContinuousClock c) (he : Halt e) :
      TwoHolds (realize (modes L a)) (realMat (reset η v (F e))) c := by
    obtain ⟨w,hw,ht,hg⟩ := (h e).2.1 he c hvalid hcont
    apply positive_case hm hc h0 hη hl' hvalid hw ht
    unfold F
    rw [gain_shrink]
    exact mul_neg_of_pos_of_neg hp hg
  have necessary : Stable (realize (liftTable L a η v (F e))) .hull .free → Halt e := by
    intro hst
    by_contra he
    apply negative_case h0 _ hst
    intro w hw
    unfold F
    rw [gain_shrink]
    exact mul_nonneg hp.le ((h e).2.2 he w hw)
  refine ⟨critical hs h0 hl',fun u => ?_,fun c hvalid hcont => ⟨yes c hvalid hcont,fun k hk =>
    ⟨fun he => (yes c hvalid hcont he).pieces hk,fun hh => necessary hh.free⟩⟩⟩
  rw [free_stable (Nat.succ_pos _) _ u .hull]
  exact ⟨fun he => ((yes .free trivial trivial he).pieces le_rfl).free,necessary⟩

theorem PaperTwoReduction.complete [NeZero d] {D : Table m d} {C : ℕ → RatMat d}
    (h : PaperTwoReduction D C) {k : ℕ} (hk : 2 ≤ k) {c : Timing} (hc : ValidClock c)
    (hcc : ContinuousClock c) (he : EffectiveClock c) :
    FixedComplete (m+1) d (bounded .hull c k) ∧
    SigmaComplete (domain (fun _ _ _ => True)) (language (bounded .hull c k)) :=
  complete_of_table (Nat.succ_pos _) (NeZero.pos d) h.2.1
    (fun e => ((h.2.2 e).2.2 c hc hcc).2 k hk) (Search.selected_re _ hc he (some k))

theorem paper_B_many :
    CompleteNat Halt ∧
    ∃ (m d : ℕ) (D : Table m d) (C : ℕ → RatMat d), 0 < m ∧ 0 < d ∧
      PaperTwoReduction D C ∧
      ∀ k : ℕ, 2 ≤ k → ∀ c, ValidClock c → ContinuousClock c → EffectiveClock c →
        FixedComplete (m+1) d (bounded .hull c k) ∧
        SigmaComplete (domain (fun _ _ _ => True)) (language (bounded .hull c k)) := by
  obtain ⟨m,d,D,C,hm,hd,h⟩ := two_reduction
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨halt_complete,m,d,D,C,hm,hd,h,fun k hk _ hc hcc he => h.complete hk hc hcc he⟩

end OpenLoop
end
