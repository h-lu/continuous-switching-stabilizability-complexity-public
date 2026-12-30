module

public import OpenSwitch.Proofs.ProjectionFlow
public import OpenSwitch.Proofs.Critical

/-!
Transfer discrete gains to continuous periods and obtain exponent zero in the negative case.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Hold

variable {L : Family m d} {u f : Vec d} {w : Word d} {c : Timing} {e : ℕ}

def TimesCorrect (L : Family m d) (e : ℕ) :=
  ∀ c, ValidClock c →
    (Halt e → ∃ w, GoodPeriod L .listed c w) ∧
    ∀ u, (Halt e ↔ Stable L u c) ∧ (¬ Halt e → optimal L u c = 0)

theorem pair_one {z y : QVec d} (h : pairQ y z = 1) :
    gain (asReal y) 1 (asReal z) = 1 := by rw [gain_one,← PolyCircuit.pair_real,h]; norm_num

variable [NeZero d]

theorem free_hull (hm : 0 < m) {a : Control} (hc : ValidClock c)
    (h : Stable L a c) : Stable L .hull .free := by
  obtain ⟨w,hw,ht,hρ⟩ := (stable_iff_radius hm hc).mp h
  exact (hw.free.hull.period_iff ht).mpr hρ |>.stable

theorem nonnegative_of_no (hm : 0 < m)
    (hh : ¬ Stable L .hull .free) (hc : ValidClock c) (a : Control) :
    0 ≤ optimal L a c :=
  le_of_not_gt fun h => hh (free_hull hm hc ((stable_iff_optimal hm hc).mpr h))

theorem from_period (ha : GoodPeriod L .listed c w) (a : Control) : Stable L a c :=
  ((ha.1.of_listed a).period_iff ha.pos |>.mpr ha.radius_lt).stable

theorem criterion (hm : 0 < m)
    (h₀ : ∃ i, abscissa (L i) = 0)
    (hy : ∀ c, ValidClock c → Halt e → ∃ w, GoodPeriod L .listed c w)
    (hn : ¬ Halt e → ¬ Stable L .hull .free) : TimesCorrect L e := by
  intro c hc
  refine ⟨hy c hc,fun a => ⟨⟨fun he => ?_,fun h => ?_⟩,fun he => ?_⟩⟩
  · obtain ⟨_,h⟩ := hy c hc he; exact from_period h a
  · by_contra he
    exact hn he (free_hull hm hc h)
  · obtain ⟨i,hi⟩ := h₀
    exact le_antisymm (((allowed_index L a i).optimal_le hm c).trans_eq hi)
      (nonnegative_of_no hm (hn he) hc _)

theorem close_return (h : gain f 1 u = 1) (hc : ValidClock c) (hw : Legal L .listed c w)
    (hg : |gain f (endpoint w) u| < 1) :
    ∃ v, GoodPeriod (appendMode L (back 1 u f)) .listed c v := by
  obtain ⟨T,hT⟩ := long_return h zero_lt_one (hw.append_mode _) (Allowed.last L _ _) hg
  obtain ⟨t,ht,hd⟩ := Duration.exists_gt hc T
  exact ⟨_,hT t ht.le hd⟩

theorem square_period {Q : Table m d} (hp : ∀ i, Q i * Q i = Q i) {v g : QVec d}
    (h : pairQ g v = 1) (hc : ValidClock c) {l : List (Fin m)}
    (hg : PolyCircuit.evalQ Q v g l = 0) :
    ∃ w, GoodPeriod (appendMode (damp (realize Q)) (back 1 (asReal v) (asReal g))) .listed c w := by
  have hl := (((continuous_gain (asReal g) (asReal v)).tendsto _).comp (repeated_limit hp l)).abs
  rw [← PolyCircuit.cast_eval,hg,Rat.cast_zero,abs_zero] at hl
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨t,ht,hd⟩ := Duration.exists_gt hc T
  exact close_return (pair_one h) hc (repeat_legal _ _ hd) (hT t ht.le)

end Hold

end OpenLoop
end
