module

public import OpenSwitch.Proofs.Words

/-!
# Signals from sequences of holds

Cuts need only tend to infinity. No common lower bound on the lengths is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {A : Signal d} {F : ℝ → Signal d} {L : Family m d} {w v : Word d}
  {u : Control} {c : Timing} {K s t : ℝ}

theorem cut_cover {a : ℕ → ℝ} (hz : a 0 = 0) (ht : Tendsto a atTop atTop)
    (hs : 0 ≤ s) : ∃ i, s ∈ Ico (a i) (a (i+1)) := by
  have h : ∃ i, s < a i := (ht.eventually (eventually_gt_atTop s)).exists
  have hi := Nat.find_spec h
  have hp : Nat.find h ≠ 0 := by rw [Ne, Nat.find_eq_zero, hz]; exact not_lt.mpr hs
  obtain ⟨i,hi'⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [hi'] at hi
  exact ⟨i,not_lt.mp (Nat.find_min h (by omega)),hi⟩

theorem cut_unique {a : ℕ → ℝ} (ha : StrictMono a) {i j : ℕ}
    (hi : s ∈ Ico (a i) (a (i+1))) (hj : s ∈ Ico (a j) (a (j+1))) : i = j := by
  have h₁ := ha.lt_iff_lt.mp (hi.1.trans_lt hj.2)
  have h₂ := ha.lt_iff_lt.mp (hj.1.trans_lt hi.2)
  omega

theorem sequence_signal {a : ℕ → ℝ} (hz : a 0 = 0) (ht : Tendsto a atTop atTop)
    (B : ℕ → Mat d) (hd : ∀ i, Duration c (a (i+1) - a i))
    (hb : ∀ i, Allowed L u (B i)) :
    ∃ A, Admissible L u c A ∧ ∀ i, ∀ r ∈ Ico (a i) (a (i+1)), A r = B i := by
  have hm : StrictMono a := strictMono_nat_of_lt_succ (fun i => sub_pos.mp (hd i).1)
  have hn (i : ℕ) : 0 ≤ a i := hz ▸ hm.monotone (Nat.zero_le i)
  let A : Signal d := fun t => if h : 0 ≤ t then B (cut_cover hz ht h).choose else B 0
  have hA (i : ℕ) (r : ℝ) (hr : r ∈ Ico (a i) (a (i+1))) : A r = B i := by
    have hr' := (hn i).trans hr.1
    dsimp [A]
    rw [dite_eq_left hr', cut_unique hm (cut_cover hz ht hr').choose_spec hr]
  have ha : Measurable A := by
    intro S _
    have he : A ⁻¹' S = (Iio 0 ∩ { _t : ℝ | B 0 ∈ S }) ∪
        ⋃ i, Ico (a i) (a (i+1)) ∩ { _t : ℝ | B i ∈ S } := by
      ext r
      constructor
      · intro h
        change A r ∈ S at h
        by_cases hr : 0 ≤ r
        · obtain ⟨i,hi⟩ := cut_cover hz ht hr
          rw [hA i r hi] at h
          exact Or.inr (mem_iUnion.mpr ⟨i,hi,h⟩)
        · exact Or.inl ⟨not_le.mp hr,by simpa [A,hr] using h⟩
      · rintro (⟨hr,h⟩|h)
        · rw [mem_preimage, show A r = B 0 from dite_eq_right (not_le.mpr hr)]
          exact h
        · obtain ⟨i,hi,h'⟩ := mem_iUnion.mp h
          rw [mem_preimage, hA i r hi]
          exact h'
    rw [he]
    exact (measurableSet_Iio.inter (.const _)).union
      (.iUnion (fun _ => measurableSet_Ico.inter (.const _)))
  refine ⟨A,⟨ha.aemeasurable,?_,Or.inr (Or.inr ⟨a,hz,ht,?_⟩)⟩,hA⟩
  · intro t h
    obtain ⟨i,hi⟩ := cut_cover hz ht h
    rw [hA _ _ hi]
    exact hb i
  · exact fun i => ⟨hd i, fun r hr =>
      (hA i r hr).trans (hA i (a i) ⟨le_rfl,hm (Nat.lt_succ_self i)⟩).symm⟩

def cycleCut (w : Word d) (k : ℕ) : ℝ :=
  ↑(k / w.length) * elapsed w + elapsed (w.take (k % w.length))

theorem cycleCut_idx (w : Word d) (r i : ℕ) (hi : i < w.length) :
    cycleCut w (w.length * r + i) = r * elapsed w + elapsed (w.take i) := by
  have h := Nat.zero_lt_of_lt hi
  rw [cycleCut, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.add_comm (w.length * r),
    Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt hi, Nat.zero_add]

theorem cycleCut_start (w : Word d) (r : ℕ) (h : 0 < w.length) :
    cycleCut w (w.length * r) = r * elapsed w := by
  simpa using cycleCut_idx w r 0 h

theorem cycleCut_end (w : Word d) (r i : ℕ) (h : 0 < w.length) (hi : i ≤ w.length) :
    cycleCut w (w.length * r + i) = r * elapsed w + elapsed (w.take i) := by
  rcases hi.eq_or_lt with he|hl
  · rw [he, ← Nat.mul_succ, cycleCut_start w _ h, List.take_length, Nat.cast_succ,
      add_mul, one_mul]
  · exact cycleCut_idx w r i hl

theorem cycleCut_diff (w : Word d) (r i : ℕ) (hi : i < w.length) :
    cycleCut w (w.length*r+i+1) - cycleCut w (w.length*r+i) = w[i].1 := by
  rw [add_assoc, cycleCut_end w r (i+1) (Nat.zero_lt_of_lt hi) hi, cycleCut_idx w r i hi,
    List.take_succ_eq_append_getElem hi]
  simp only [elapsed_append, elapsed_cons, elapsed_nil]
  ring

theorem Legal.repeats (hw : Legal L u c w) (ht : 0 < elapsed w) :
    ∃ A, Admissible L u c A ∧ Repeats w A := by
  have hl : 0 < w.length := List.length_pos_iff.mpr (by intro e; simp [e] at ht)
  let B : ℕ → Mat d := fun i => w[i % w.length]'(Nat.mod_lt i hl) |>.2
  have hz : cycleCut w 0 = 0 := by simpa using cycleCut_start w 0 hl
  have hd (i : ℕ) : Duration c (cycleCut w (i+1) - cycleCut w i) := by
    have h := cycleCut_diff w (i/w.length) (i%w.length) (Nat.mod_lt i hl)
    rw [Nat.div_add_mod] at h
    rw [h]
    exact (hw _ (List.getElem_mem _)).1
  have hm : StrictMono (cycleCut w) :=
    strictMono_nat_of_lt_succ (fun i => sub_pos.mp (hd i).1)
  have htop : Tendsto (cycleCut w) atTop atTop := by
    apply hm.monotone.tendsto_atTop_atTop
    intro b
    obtain ⟨r,hr⟩ := exists_nat_ge (b / elapsed w)
    exact ⟨w.length*r,by rw [cycleCut_start w _ hl]; exact (div_le_iff₀ ht).mp hr⟩
  obtain ⟨A,ha,hA⟩ := sequence_signal hz htop B hd (fun i =>
    (hw _ (List.getElem_mem (Nat.mod_lt i hl))).2)
  refine ⟨A,ha,ht,?_⟩
  intro r i t ht0 ht1
  rw [List.get_eq_getElem] at ht1 ⊢
  rw [← cycleCut_idx w r i.val i.isLt]
  have he : B (w.length*r+i.val) = w[i.val].2 := by
    simp [B,Nat.mod_eq_of_lt i.isLt]
  rw [← he]
  exact hA _ _ ⟨le_add_of_nonneg_right ht0,by linarith [cycleCut_diff w r i.val i.isLt]⟩


theorem cut_word {a : ℕ → ℝ} (ha : Admissible L u c A) (hz : a 0 = 0)
    (h : ∀ i, Duration c (a (i+1) - a i) ∧ ∀ t ∈ Ico (a i) (a (i+1)), A t = A (a i))
    (n : ℕ) : ∃ w, Legal L u c w ∧ Plays A 0 w ∧ elapsed w = a n := by
  induction n with
  | zero => exact ⟨[],legal_nil,plays_nil,hz.symm⟩
  | succ n ih =>
    obtain ⟨w,hw,hp,he⟩ := ih
    have hn : 0 ≤ a n := he ▸ hw.nonneg
    refine ⟨w ++ [(a (n+1) - a n,A (a n))],
      legal_append.mpr ⟨hw,legal_cons.mpr ⟨⟨(h n).1,ha.2.1 _ hn⟩,legal_nil⟩⟩,
      plays_append.mpr ⟨hp,plays_cons.mpr ⟨?_,plays_nil⟩⟩,?_⟩
    · rw [zero_add,he]
      exact fun r hr hr' => (h n).2 _ ⟨le_add_of_nonneg_right hr, by dsimp at hr'; linarith⟩
    · simp [he]

theorem Concatenated.cofinal (hx : Concatenated L u c A) (ha : Admissible L u c A)
    (hc : ValidClock c) :
    ∃ᶠ t : ℝ in atTop, ∃ w, Legal L u c w ∧ Plays A 0 w ∧ elapsed w = t := by
  rw [frequently_atTop]
  intro T
  rcases hx with ⟨w,hw,hp,B,hB,he⟩ | ⟨a,hz,ht,h⟩
  · obtain ⟨t,ht,hd⟩ := Duration.exists_gt hc T
    refine ⟨elapsed w + t,by linarith [hw.nonneg],w ++ [(t,B)],
      legal_append.mpr ⟨hw,legal_cons.mpr ⟨⟨hd,hB⟩,legal_nil⟩⟩,
      plays_append.mpr ⟨hp,plays_cons.mpr ⟨?_,plays_nil⟩⟩,by simp⟩
    exact fun r hr _ => he _ (by linarith)
  · obtain ⟨n,hn⟩ := (ht.eventually (eventually_ge_atTop T)).exists
    exact ⟨a n,hn,cut_word ha hz h n⟩

end OpenLoop
end
