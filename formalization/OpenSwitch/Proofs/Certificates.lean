module

public import OpenSwitch.Proofs.Products
public import OpenSwitch.Proofs.Codec

/-!
# Dense countable words

An instruction stores a grid count or a rational duration, and a listed index
or a finite array of rational weights. Unused fields may have any value.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem continuous_matrix_exp : Continuous (NormedSpace.exp : Mat d → Mat d) := by
  have h := NormedSpace.continuousOn_exp (𝕂 := ℝ) (𝔸 := Mat d)
  rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top, continuousOn_univ] at h
  exact h

theorem rat_from_above (x : ℝ) : ∃ q : ℕ → ℚ, (∀ n, x < (q n : ℝ)) ∧
    Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
  have h (n : ℕ) := exists_rat_btwn (lt_add_of_pos_right x
    (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1)))
  choose q hq hq' using h
  exact ⟨q,hq,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x)
    (fun n => (hq n).le) (fun n => (hq' n).le)⟩

theorem Simplex.dense (hm : 0 < m) {p : Vec m} (hp : Simplex p) :
    ∃ q : ℕ → Fin m → ℚ, (∀ n, Simplex (fun i => q n i)) ∧
      Tendsto (fun n i => (q n i : ℝ)) atTop (𝓝 p) := by
  choose r hr hr' using fun i => rat_from_above (p i)
  let S (n : ℕ) := ∑ i, (r i n : ℝ)
  have h (i : Fin m) (n : ℕ) := (hp.1 i).trans_lt (hr i n)
  have hs (n : ℕ) : 0 < S n :=
    Finset.sum_pos (fun i _ => h i n) ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  have hs' : Tendsto S atTop (𝓝 1) := by
    rw [← hp.2]
    exact tendsto_finsetSum _ (fun i _ => hr' i)
  refine ⟨fun n i => r i n / ∑ j, r j n,?_,?_⟩
  · intro n
    simp only [Rat.cast_div, Rat.cast_sum]
    exact ⟨fun i => div_nonneg (h i n).le (hs n).le,by
      rw [← Finset.sum_div]; exact div_self (hs n).ne'⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    simp only [Rat.cast_div, Rat.cast_sum]
    simpa only [Pi.div_def,div_one] using (hr' i).div hs' one_ne_zero

namespace Search

abbrev Span := ℕ × ℚ
abbrev Mode := ℕ × List ℚ
abbrev Instr := Span × Mode
abbrev Script := List Instr

def time (c : Timing) (a : Span) : ℝ :=
  match c with
  | .grid γ _ => a.1 * γ
  | _ => a.2

def wellTime (c : Timing) (a : Span) : Prop :=
  match c with
  | .free => 0 < a.2
  | .dwell τ => τ < a.2
  | .grid _ h => h ≤ a.1

def weights (m : ℕ) (v : Mode) : Fin m → ℚ := fun i => v.2.getD i.val 0

def wellMode (m : ℕ) (u : Control) (v : Mode) : Prop :=
  match u with
  | .listed => v.1 < m
  | .hull => Simplex (fun i => weights m v i)

def generator (L : Table m d) (u : Control) (v : Mode) : RatMat d :=
  match u with
  | .listed => if h : v.1 < m then L ⟨v.1,h⟩ else 0
  | .hull => ∑ i, weights m v i • L i

def word (L : Table m d) (u : Control) (c : Timing) (s : Script) : Word d :=
  s.map fun a => (time c a.1,realMat (generator L u a.2))

def Well (m : ℕ) (u : Control) (c : Timing) (s : Script) : Prop :=
  ∀ a ∈ s, wellTime c a.1 ∧ wellMode m u a.2

variable {L : Table m d} {u : Control} {c : Timing} {s : Script}

theorem wellTime.spec (hc : ValidClock c) {a : Span} (ha : wellTime c a) :
    Duration c (time c a) ∧ SearchTime c (time c a) := by
  cases c with
  | free =>
    change 0 < a.2 at ha
    exact ⟨⟨Rat.cast_pos.mpr ha,trivial⟩,a.2,ha,rfl⟩
  | dwell τ =>
    change τ < (a.2:ℝ) at ha
    exact ⟨⟨lt_trans (show 0 < τ from hc) ha,ha.le⟩,a.2,ha,rfl⟩
  | grid γ h =>
    have hγ : 0 < γ := hc.1
    have hr : 0 < a.1 := le_trans hc.2 ha
    exact ⟨⟨mul_pos (by exact_mod_cast hr) hγ,a.1,ha,rfl⟩,a.1,ha,rfl⟩

theorem generator_hull (L : Table m d) (v : Mode) :
    realMat (generator L .hull v) = mix (realize L) (fun i => weights m v i) := by
  ext i j
  simp [realMat,generator,mix,realize,Matrix.sum_apply]

theorem wellMode.spec {v : Mode} (hv : wellMode m u v) (L : Table m d) :
    Allowed (realize L) u (realMat (generator L u v)) ∧
      (u = .hull → ∃ p : Fin m → ℚ, Simplex (fun i => p i) ∧
        realMat (generator L u v) = mix (realize L) (fun i => p i)) := by
  cases u with
  | listed =>
    change v.1 < m at hv
    exact ⟨⟨⟨v.1,hv⟩,by simp [generator,hv,realize]⟩,by simp⟩
  | hull =>
    exact ⟨⟨_,hv,generator_hull L v⟩,fun _ => ⟨_,hv,generator_hull L v⟩⟩

theorem Well.legal (hc : ValidClock c) (h : Well m u c s) (L : Table m d) :
    Legal (realize L) u c (word L u c s) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact ⟨((h b hb).1.spec hc).1,((h b hb).2.spec L).1⟩

theorem denseTime {t : ℝ} (ht : Duration c t) :
    ∃ a : ℕ → Span, (∀ n, wellTime c (a n)) ∧
      Tendsto (fun n => time c (a n)) atTop (𝓝 t) := by
  obtain ⟨q,hq,hq'⟩ := rat_from_above t
  cases c with
  | free => exact ⟨fun n => (0,q n),fun n => Rat.cast_pos.mp (ht.1.trans (hq n)),hq'⟩
  | dwell τ => exact ⟨fun n => (0,q n),fun n => lt_of_le_of_lt ht.2 (hq n),hq'⟩
  | grid γ h =>
    obtain ⟨r,hr,rfl⟩ := ht.2
    exact ⟨fun _ => (r,0),fun _ => hr,tendsto_const_nhds⟩

theorem denseMode (hm : 0 < m) {B : Mat d} (h : Allowed (realize L) u B) :
    ∃ v : ℕ → Mode, (∀ n, wellMode m u (v n)) ∧
      Tendsto (fun n => realMat (generator L u (v n))) atTop (𝓝 B) := by
  cases u with
  | listed =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨fun _ => (i.val,[]),fun _ => i.isLt,by simp [generator,realize]⟩
  | hull =>
    obtain ⟨p,hp,rfl⟩ := h
    obtain ⟨q,hq,ht⟩ := hp.dense hm
    let v (n : ℕ) : Mode := (0,List.ofFn (q n))
    have hq' (n : ℕ) : weights m (v n) = q n := by ext; simp [weights,v]
    refine ⟨v,fun n => ?_,?_⟩
    · unfold wellMode
      rw [hq']
      exact hq n
    · simp only [generator_hull,hq']
      exact ((continuous_mix _).tendsto _).comp ht


theorem denseWord (hm : 0 < m) {w : Word d} (hw : Legal (realize L) u c w) :
    ∃ a : ℕ → Script, (∀ n, Well m u c (a n) ∧ (a n).length = w.length) ∧
      Tendsto (fun n => endpoint (word L u c (a n))) atTop (𝓝 (endpoint w)) := by
  induction w with
  | nil => exact ⟨fun _ => [],fun _ => ⟨by simp [Well],rfl⟩,tendsto_const_nhds⟩
  | cons a w ih =>
    obtain ⟨⟨ht,hv⟩,hw⟩ := legal_cons.mp hw
    obtain ⟨t,h₁,h₂⟩ := denseTime ht
    obtain ⟨v,h₃,h₄⟩ := denseMode hm hv
    obtain ⟨s,hs,hlim⟩ := ih hw
    refine ⟨fun n => (t n,v n) :: s n,fun n => ⟨?_,by simp [(hs n).2]⟩,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|h
      · exact ⟨h₁ n,h₃ n⟩
      · exact (hs n).1 b h
    · have hflow := (continuous_matrix_exp.tendsto _).comp (h₂.smul h₄)
      simpa only [word,List.map_cons,endpoint_cons,Function.comp_def,flow] using hlim.mul hflow

@[simp] theorem length_word : (word L u c s).length = s.length := List.length_map _

def Success (L : Table m d) (u : Control) (c : Timing) (s : Script) : Prop :=
  Well m u c s ∧ s ≠ [] ∧ radius (endpoint (word L u c s)) < 1

variable [NeZero d]

theorem success_of_period (hm : 0 < m) {w : Word d} (hg : GoodPeriod (realize L) u c w) :
    ∃ s, Success L u c s ∧ s.length = w.length := by
  obtain ⟨q,hq,hq'⟩ := radius_lt_one_iff.mp hg.radius_lt
  obtain ⟨s,hs,hlim⟩ := denseWord hm hg.1
  obtain ⟨n,hn⟩ := ((hlim.pow q).norm.eventually (gt_mem_nhds hq')).exists
  have hne : w ≠ [] := by intro h; simpa [h] using hg.pos
  refine ⟨s n,⟨(hs n).1,?_,radius_lt_one_iff.mpr ⟨q,hq,hn⟩⟩,(hs n).2⟩
  exact List.length_pos_iff.mp ((hs n).2.symm ▸ List.length_pos_iff.mpr hne)

theorem Success.certificate (h : Success L u c s) (hc : ValidClock c) :
    Certificate L u c (word L u c s) := by
  have hleg := h.1.legal hc L
  refine ⟨hleg,hleg.pos (by simpa [word] using h.2.1),?_,radius_lt_one_iff.mp h.2.2⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact ⟨((h.1 b hb).1.spec hc).2,((h.1 b hb).2.spec L).2⟩

theorem certificate_period {w : Word d} (h : Certificate L u c w) :
    GoodPeriod (realize L) u c w :=
  (h.1.period_iff h.2.1).mpr (radius_lt_one_iff.mpr h.2.2.2)

theorem stable_iff_success (hm : 0 < m) (hc : ValidClock c) :
    Stable (realize L) u c ↔ ∃ s, Success L u c s := by
  rw [stable_iff_period hm hc]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨s,hs,_⟩ := success_of_period hm hw
    exact ⟨s,hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨_,certificate_period (hs.certificate hc)⟩

theorem pieces_iff_success (hm : 0 < m) (hc : ValidClock c) {k : ℕ} :
    Pieces (realize L) u c k ↔ ∃ s, Success L u c s ∧ s.length ≤ k := by
  constructor
  · rintro ⟨w,hw,hk⟩
    obtain ⟨s,hs,hl⟩ := success_of_period hm hw
    exact ⟨s,hs,hl.trans_le hk⟩
  · rintro ⟨s,hs,hk⟩
    exact ⟨_,certificate_period (hs.certificate hc),by simpa using hk⟩

theorem stable_iff_certificate (hm : 0 < m) (hc : ValidClock c) :
    Stable (realize L) u c ↔ ∃ w, Certificate L u c w := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := (stable_iff_success hm hc).mp h
    exact ⟨_,hs.certificate hc⟩
  · rintro ⟨w,h⟩
    exact (certificate_period h).stable

theorem pieces_iff_certificate (hm : 0 < m) (hc : ValidClock c) (k : ℕ) :
    Pieces (realize L) u c k ↔ ∃ w, Certificate L u c w ∧ w.length ≤ k := by
  constructor
  · intro h
    obtain ⟨s,hs,hk⟩ := (pieces_iff_success hm hc).mp h
    exact ⟨_,hs.certificate hc,by simpa using hk⟩
  · rintro ⟨w,h,hk⟩
    exact ⟨w,certificate_period h,hk⟩

end Search
end OpenLoop
end
