module

public import OpenSwitch.Proofs.Schedule
public import OpenSwitch.Proofs.GraphScheme
/-! Bounds over all intervals of the harmonic schedule. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem EntryNN.op_bound {B : Mat d} {v : Vec d} (h : EntryNN B) (hv : ∀ i, 0 < v i)
    {t : ℝ} (ht : 0 ≤ t) (hB : ∀ i, B.mulVec v i ≤ t * v i) :
    ‖B‖ ≤ (1+∑ i, ∑ j, v i / v j) * t := by
  refine (Search.norm_le_mass _).trans ?_
  rw [add_mul]
  refine le_add_of_nonneg_of_le (by simpa using ht) ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_of_nonneg (h i j),div_mul_eq_mul_div,le_div_iff₀ (hv j),mul_comm (v i)]
  refine le_trans ?_ (hB i)
  unfold Matrix.mulVec dotProduct
  exact Finset.single_le_sum (f := fun k => B i k * v k)
    (fun k _ => mul_nonneg (h i k) (hv k).le) (Finset.mem_univ j)

namespace Dwell
variable {L : Family m d} {A : Signal d} {F : ℝ → Signal d}
  {K r C : ℝ} {x : Vec d} {w : List (Fin m)}

def cost (k : ℕ) := ∑ i ∈ Finset.range k, duration i ^ 3

theorem Scheme.blocks (S : Scheme L r w x C)
    (ha : Coeff A K) (hf : Fundamental A F)
    (hp : ∀ k, Plays A (tick w k) (cycle L w (duration k))) {i j : ℕ} (hij : i ≤ j) :
    EntryNN (F (tick w i) (tick w j)) ∧
    ∀ l, (F (tick w i) (tick w j)).mulVec x l ≤
      Real.exp (r*(tick w j-tick w i) + C*(cost j - cost i)) * x l := by
  have hm := (tick_strict S.len).monotone
  have h₀ : 0 ≤ tick w i := by simpa using hm (Nat.zero_le i)
  induction j, hij using Nat.le_induction with
  | base =>
    rw [hf.self h₀]
    exact ⟨.one,by simp⟩
  | succ j hij ih =>
    have hj := hm hij
    have hF := hf.word ha (h₀.trans hj)
      (cycle_legal L w (c := .free) ⟨(duration_mem j).1,trivial⟩) (hp j)
    rw [cycle_elapsed,← tick_succ] at hF
    rw [hf.comp h₀ hj (hm j.le_succ),hF]
    obtain ⟨hn,he⟩ := S.step _ (duration_mem j)
    refine ⟨hn.mul ih.1,fun l => ?_⟩
    let a := r*(tick w j-tick w i)+C*(cost j-cost i)
    let b := r*(2*w.length*duration j)+C*duration j^3
    have hab : r*(tick w (j+1)-tick w i)+C*(cost (j+1)-cost i) = a+b := by
      unfold a b cost
      rw [tick_succ,Finset.sum_range_succ]
      ring
    rw [← Matrix.mulVec_mulVec,hab,Real.exp_add,mul_assoc]
    have hl := hn.mono (y := Real.exp a • x) ih.2 l
    rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (he l) (Real.exp_pos _).le)

theorem Scheme.block_bound (S : Scheme L r w x C)
    (ha : Coeff A K) (hf : Fundamental A F)
    (hp : ∀ k, Plays A (tick w k) (cycle L w (duration k))) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i j, i ≤ j →
      ‖F (tick w i) (tick w j)‖ ≤ Real.exp (c + r*(tick w j-tick w i)) := by
  let B := 1+∑ i, ∑ j, x i / x j
  let E := ∑' i, duration i ^ 3
  have hb : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => (div_pos (S.pos i) (S.pos j)).le)
  have hp' (i : ℕ) : 0 ≤ duration i ^ 3 := pow_nonneg (duration_mem _).1.le _
  have hc := S.cp
  have hE : 0 ≤ E := tsum_nonneg hp'
  refine ⟨Real.log B + C*E,add_nonneg (Real.log_nonneg hb) (mul_nonneg hc.le hE),?_⟩
  intro i j hij
  obtain ⟨hn,hh⟩ := S.blocks ha hf hp hij
  refine (hn.op_bound S.pos (Real.exp_pos _).le hh).trans ?_
  change B * _ ≤ _
  rw [add_assoc,Real.exp_add (Real.log B),Real.exp_log (zero_lt_one.trans_le hb)]
  have hcost : cost j - cost i ≤ E := (sub_le_self _ (Finset.sum_nonneg
    (fun k _ => hp' k))).trans (cube_sum.sum_le_tsum _ (fun k _ => hp' k))
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hb)
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hcost hc.le]


variable [NeZero d]

theorem Scheme.uniform (S : Scheme L r w x C)
    (ha : Coeff A K) (hf : Fundamental A F)
    (hp : ∀ k, Plays A (tick w k) (cycle L w (duration k))) :
    ∃ b : ℝ, 0 < b ∧ ∀ s t, 0 ≤ s → s ≤ t → ‖F s t‖ ≤ b * Real.exp (r*(t-s)) := by
  obtain ⟨c,hc,h⟩ := S.block_bound ha hf hp
  let E := (K+|r|)*(2*w.length)
  have hK := ha.nonneg
  have hE : 0 ≤ E := by unfold E; positivity
  have short (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hl : t-s ≤ 2*w.length) :
      ‖F s t‖ ≤ Real.exp (E+r*(t-s)) := by
    refine (hf.bounds ha hs hst).2.trans (Real.exp_le_exp.mpr ?_)
    have he : (K-r)*(t-s) ≤ E := mul_le_mul (by linarith only [neg_le_abs r]) hl
      (sub_nonneg.mpr hst) (by positivity)
    linarith
  refine ⟨Real.exp (2*E+c),Real.exp_pos _,fun s t hs hst => ?_⟩
  obtain ⟨i,hi,hi'⟩ := cut_cover (tick_zero w) (tick_top S.len) hs
  obtain ⟨j,hj,hj'⟩ := cut_cover (tick_zero w) (tick_top S.len) (hs.trans hst)
  have len (k) : tick w (k+1) ≤ tick w k + 2*w.length := by
    rw [tick_succ]
    exact add_le_add_right (mul_le_of_le_one_right (by positivity) (duration_mem k).2) _
  rw [← Real.exp_add]
  rcases le_or_gt (i+1) j with hij|hij
  · have hm := (tick_strict S.len).monotone hij
    have ht := hs.trans (hi'.le.trans hm)
    rw [hf.comp hs hi'.le (hm.trans hj),hf.comp (hs.trans hi'.le) hm hj]
    refine (norm_mul_le _ _).trans (le_trans
      (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (short _ _ ht hj (by linarith [len j])) (h _ _ hij)
          (norm_nonneg _) (Real.exp_pos _).le))
        (short _ _ hs hi'.le (by linarith [len i])) (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) ?_)
    rw [← Real.exp_add,← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  · have hm := (tick_strict S.len).monotone (show j+1 ≤ i+1 by omega)
    exact (short _ _ hs hst (by linarith [len i])).trans (Real.exp_le_exp.mpr (by linarith))

theorem Scheme.attained (S : Scheme L r w x C) :
    ∃ A F, ∃ K : ℝ, Admissible L .listed .free A ∧ Concatenated L .listed .free A ∧
      Fundamental A F ∧ 0 < K ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖F s t‖ ≤ K * Real.exp (r*(t-s)) := by
  obtain ⟨A,ha,hh,hp⟩ := run_cycles L S.len
  obtain ⟨K,hK⟩ := ha.hasBound
  obtain ⟨b,hb,h⟩ := S.uniform hK ha.fundamental hp
  exact ⟨A,_,b,ha,hh,ha.fundamental,hb,h⟩

end Dwell
end OpenLoop
end
