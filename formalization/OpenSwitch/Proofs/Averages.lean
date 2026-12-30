module

public import OpenSwitch.Proofs.Words
public import Mathlib.Analysis.Convex.Integral

/-!
# Reproducing the time and first integral by listed holds
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {A : Signal d} {L : Family m d} {w : Word d}
  {u : Control} {c : Timing} {s t K : ℝ}

def mixing (L : Family m d) : Vec m →ₗ[ℝ] Mat d where
  toFun := mix L
  map_add' p q := by simp [mix, add_smul, Finset.sum_add_distrib]
  map_smul' a p := by simp [mix, Finset.smul_sum, smul_smul]

theorem continuous_mix (L : Family m d) : Continuous (mix L) :=
  (mixing L).continuous_of_finiteDimensional

theorem Simplex.le_one {p : Vec m} (h : Simplex p) (i : Fin m) : p i ≤ 1 :=
  (Finset.single_le_sum (s := Finset.univ) (fun j _ => h.1 j) (Finset.mem_univ i)).trans_eq h.2

theorem compact_simplex (m : ℕ) : IsCompact {p : Vec m | Simplex p} := by
  apply (isCompact_Icc (a := (0 : Vec m)) (b := 1)).of_isClosed_subset
  · have he : {p : Vec m | Simplex p} =
        (⋂ i, {p : Vec m | 0 ≤ p i}) ∩ {p : Vec m | ∑ i, p i = 1} := by
      ext
      simp [Simplex]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · exact fun _ hp => ⟨hp.1,hp.le_one⟩

theorem convex_simplex (m : ℕ) : Convex ℝ {p : Vec m | Simplex p} := by
  intro p hp q hq a b ha hb he
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.2, hq.2, mul_one, he]

theorem inHull_image (L : Family m d) :
    {B | InHull L B} = mixing L '' {p : Vec m | Simplex p} := by
  ext B
  change (∃ p, Simplex p ∧ B = mix L p) ↔ ∃ p, Simplex p ∧ mix L p = B
  simp [eq_comm]

theorem compact_hull (L : Family m d) : IsCompact {B | InHull L B} := by
  rw [inHull_image]
  exact (compact_simplex m).image (continuous_mix L)

theorem convex_hull (L : Family m d) : Convex ℝ {B | InHull L B} := by
  rw [inHull_image]
  exact (convex_simplex m).linear_image (mixing L)

theorem Admissible.average (ha : Admissible L u c A) (hs : 0 ≤ s) (hst : s < t) :
    ∃ p, Simplex p ∧ (∫ r in s..t, A r) = (t-s) • mix L p := by
  have h₀ : volume (Ioc s t) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)).ne'
  have h₁ : volume (Ioc s t) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  obtain ⟨K,hb⟩ := ha.hasBound
  have hi := (hb.integrable hs hst.le).1
  have hm : ∀ᵐ r ∂volume.restrict (Ioc s t), A r ∈ {B | InHull L B} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using
      (ha.2.1 r (hs.trans hr.1.le)).hull
  obtain ⟨p,hp,he⟩ := (convex_hull L).set_average_mem (compact_hull L).isClosed h₀ h₁ hm hi
  refine ⟨p,hp,?_⟩
  rw [intervalIntegral.integral_of_le hst.le, ← he]
  simpa [Real.volume_real_Ioc, hst.le] using (measure_smul_setAverage A h₁).symm

/-- Zero weights take no time and are omitted. -/
theorem holds_for_weights (L : Family m d) (f : Vec m) (hf : ∀ i, 0 ≤ f i) (S : Finset (Fin m)) :
    ∃ w, Legal L .listed .free w ∧ elapsed w = ∑ i ∈ S, f i ∧
      firstOrder w = ∑ i ∈ S, f i • L i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert i S hi ih =>
    obtain ⟨w,hw,ht,hf'⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rcases (hf i).eq_or_lt with hz|hz
    · exact ⟨w, hw, by simpa [← hz] using ht, by simpa [← hz] using hf'⟩
    · exact ⟨(f i,L i)::w, legal_cons.mpr ⟨⟨⟨hz,trivial⟩,i,rfl⟩,hw⟩,
        by simp [ht], by simp [hf']⟩

theorem Admissible.replace_integral (ha : Admissible L u c A) (hs : 0 ≤ s) (hst : s < t) :
    ∃ w, Legal L .listed .free w ∧ elapsed w = t-s ∧ firstOrder w = ∫ r in s..t, A r := by
  obtain ⟨p,⟨hp,hsum⟩,he⟩ := ha.average hs hst
  obtain ⟨w,hw,ht,hf⟩ := holds_for_weights L (fun i => (t-s) * p i)
    (fun i => mul_nonneg (sub_nonneg.mpr hst.le) (hp i)) Finset.univ
  refine ⟨w, hw, ?_, ?_⟩
  · rw [ht, ← Finset.mul_sum, hsum, mul_one]
  · rw [he, hf, mix, Finset.smul_sum]
    simp only [smul_smul]

theorem Legal.take (hw : Legal L u c w) (n : ℕ) : Legal L u c (w.take n) :=
  fun _ h => hw _ (List.mem_of_mem_take h)

theorem Plays.congr_right {B : Signal d} (hp : Plays A s w) (hw : Legal L u c w)
    (h : ∀ x, s ≤ x → B x = A x) : Plays B s w := by
  intro i r hr hr'
  have h₀ := (hw.take i.val).nonneg
  rw [h _ (by linarith)]
  exact hp i r hr hr'

/-- Extend a word to a measurable signal by a constant final hold. -/
theorem Legal.signal (hw : Legal L u c w) {B : Mat d} (hb : Allowed L u B) (s : ℝ) :
    ∃ A : Signal d, Measurable A ∧ (∀ t, Allowed L u (A t)) ∧ Plays A s w ∧
      ∀ t, s + elapsed w ≤ t → A t = B := by
  induction w generalizing s with
  | nil => exact ⟨fun _ => B, measurable_const, fun _ => hb, plays_nil, fun _ _ => rfl⟩
  | cons a w ih =>
    obtain ⟨⟨hd,ha⟩,hw⟩ := legal_cons.mp hw
    obtain ⟨A,hA,h₀,hp,hf⟩ := ih hw (s+a.1)
    let C : Signal d := fun x => if x < s+a.1 then a.2 else A x
    refine ⟨C, Measurable.ite measurableSet_Iio measurable_const hA, ?_,
      plays_cons.mpr ⟨?_,hp.congr_right hw ?_⟩, ?_⟩
    · intro t
      unfold C
      split
      · exact ha
      · exact h₀ t
    · intro r _ hr'
      exact ite_eq_left (add_lt_add_right hr' s)
    · intro x hx
      exact ite_eq_right (not_lt.mpr hx)
    · intro t ht
      rw [elapsed_cons, ← add_assoc] at ht
      exact (ite_eq_right (not_lt.mpr ((le_add_of_nonneg_right hw.nonneg).trans ht))).trans (hf _ ht)

theorem Legal.extend (hm : 0 < m) (hw : Legal L u c w) :
    ∃ A, Admissible L u c A ∧ Plays A 0 w := by
  have hb := allowed_index L u ⟨0,hm⟩
  obtain ⟨A,hA,h₀,hp,hf⟩ := hw.signal hb 0
  simp only [zero_add] at hf
  exact ⟨A, ⟨hA.aemeasurable, fun t _ => h₀ t, Or.inr (Or.inl ⟨w, hw, hp, _, hb, hf⟩)⟩, hp⟩

end OpenLoop
end
