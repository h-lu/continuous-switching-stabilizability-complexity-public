module

public import OpenSwitch.Proofs.SymmetricProduct
public import Mathlib.Analysis.PSeries

/-! Concatenation of words with unequal durations and the harmonic schedule. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {L : Family m d} {u : Control} {c : Timing}

theorem sequence_words {W : ℕ → Word d} {k : ℕ} (hk : 0 < k)
    (hlen : ∀ r, (W r).length = k) (hw : ∀ r, Legal L u c (W r))
    {a : ℕ → ℝ} (hz : a 0 = 0) (ht : Tendsto a atTop atTop)
    (he : ∀ r, a (r+1) = a r + elapsed (W r)) :
    ∃ A, Admissible L u c A ∧ Concatenated L u c A ∧ ∀ r, Plays A (a r) (W r) := by
  let b (i : ℕ) := a (i/k) + elapsed ((W (i/k)).take (i%k))
  have hidx (r i : ℕ) (hi : i < k) : b (k*r+i) = a r + elapsed ((W r).take i) := by
    unfold b
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hi,Nat.add_comm (k*r),
      Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hi,Nat.zero_add]
  have hstart (r : ℕ) : b (k*r) = a r := by simpa using hidx r 0 hk
  have hend (r i : ℕ) (hi : i ≤ k) : b (k*r+i) = a r + elapsed ((W r).take i) := by
    rcases hi.eq_or_lt with h|h
    · rw [h,← Nat.mul_succ,hstart,he,← hlen r,List.take_length]
    · exact hidx r i h
  have hdiff (r i : ℕ) (hi : i < k) :
      b (k*r+i+1)-b (k*r+i) = ((W r)[i]'(by rw [hlen]; exact hi)).1 := by
    have hi' : i < (W r).length := by rw [hlen]; exact hi
    rw [add_assoc,hend r (i+1) hi,hidx r i hi,List.take_succ_eq_append_getElem hi']
    simp only [elapsed_append,elapsed_cons,elapsed_nil]; ring
  have hb : b 0 = 0 := by simpa [hz] using hstart 0
  have hmod (i : ℕ) : i%k < (W (i/k)).length := by rw [hlen]; exact Nat.mod_lt i hk
  let B (i : ℕ) := ((W (i/k))[i%k]'(hmod i)).2
  have hd (i : ℕ) : Duration c (b (i+1)-b i) := by
    have h := hdiff (i/k) (i%k) (Nat.mod_lt i hk)
    rw [Nat.div_add_mod] at h
    rw [h]
    exact (hw _ _ (List.getElem_mem _)).1
  have htop : Tendsto b atTop atTop := by
    have hm : StrictMono b := strictMono_nat_of_lt_succ (fun i => sub_pos.mp (hd i).1)
    apply hm.monotone.tendsto_atTop_atTop
    intro y
    obtain ⟨r,hr⟩ := (ht.eventually (eventually_ge_atTop y)).exists
    exact ⟨k*r,by rwa [hstart]⟩
  obtain ⟨A,ha,hA⟩ := sequence_signal hb htop B hd
    (fun i => (hw _ _ (List.getElem_mem (hmod i))).2)
  refine ⟨A,ha,Or.inr ⟨b,hb,htop,fun i => ⟨hd i,fun r hr =>
    (hA i r hr).trans (hA i _ ⟨le_rfl,sub_pos.mp (hd i).1⟩).symm⟩⟩,?_⟩
  intro r i t ht₀ ht'
  have hi : i.val < k := (hlen r) ▸ i.isLt
  have hB : B (k*r+i.val) = ((W r).get i).2 := by
    have he : (k*r+i.val)/k = r := by
      rw [Nat.add_comm (k*r),Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hi,Nat.zero_add]
    simp [B,he,Nat.mod_eq_of_lt hi]
  rw [← hB,← hidx r i.val hi]
  rw [List.get_eq_getElem] at ht'
  exact hA _ _ ⟨le_add_of_nonneg_right ht₀,by linarith [hdiff r i.val hi]⟩

namespace Dwell

def duration (k : ℕ) : ℝ := 1/((k:ℝ)+1)

theorem duration_mem (k : ℕ) : duration k ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold duration; positivity,(div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mpr
    (by simp)⟩

theorem duration_diverges : Tendsto (fun n => ∑ k ∈ Finset.range n, duration k) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => (duration_mem k).1.le)).mp
  intro h
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa [show duration = fun k : ℕ => 1 / ((k:ℝ)+1) from rfl] using h))

theorem cube_sum : Summable (fun k => duration k ^ 3) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  simpa [duration,div_pow] using h

def tick (w : List (Fin m)) (k : ℕ) : ℝ := 2*w.length * ∑ i ∈ Finset.range k, duration i

@[simp] theorem tick_zero (w : List (Fin m)) : tick w 0 = 0 := by simp [tick]

theorem tick_succ (w : List (Fin m)) (k : ℕ) :
    tick w (k+1) = tick w k + 2*w.length*duration k := by
  rw [tick,tick,Finset.sum_range_succ,mul_add]

theorem tick_strict {w : List (Fin m)} (hl : 0 < w.length) : StrictMono (tick w) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [tick_succ]
  exact lt_add_of_pos_right _ (mul_pos (by positivity) (duration_mem _).1)

theorem tick_top {w : List (Fin m)} (hl : 0 < w.length) : Tendsto (tick w) atTop atTop :=
  duration_diverges.const_mul_atTop (by positivity)

theorem run_cycles (L : Family m d) {w : List (Fin m)} (hl : 0 < w.length) :
    ∃ A, Admissible L .listed .free A ∧ Concatenated L .listed .free A ∧
      ∀ k, Plays A (tick w k) (cycle L w (duration k)) :=
  sequence_words (k := 2*w.length) (by omega) (fun _ => cycle_length _ _ _)
    (fun k => cycle_legal L w ⟨(duration_mem k).1,trivial⟩)
    (tick_zero _) (tick_top hl) (by intro r; rw [tick_succ,cycle_elapsed])

end Dwell
end OpenLoop
end
