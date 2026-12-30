module

public import OpenSwitch.Proofs.Chart

/-!
Obtain uniform safety for a letter from the nondegenerate limits of its chart parameters.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Letters
variable {D R s x y ξ q : ℚ} {u v : QVec 2} {M : RatMat 2}

variable {p t : ℚ → Chart} {H : ℚ → ℚ} {s' d : ℚ}

structure Approaches (p : ℚ → Chart) (s : ℚ) : Prop where
  center : Tendsto (fun D => (p D).s) smallD (𝓝 s)
  width : Tendsto (fun D => (p D).w) smallD (𝓝 1)
  tail : Tendsto (fun D => (p D).c) smallD (𝓝 0)

theorem to_zero_mul {f g : ℚ → ℚ} {a : ℚ} (hf : Tendsto f smallD (𝓝 a))
    (hg : Tendsto g smallD (𝓝 0)) : Tendsto (fun D => f D*g D) smallD (𝓝 0) := by
  simpa using hf.mul hg

theorem letter_limit (hR : 4 < R) (hξ : 2*|s+d| < R)
    (hp : Approaches p s) (ht : Approaches t s')
    (hh : Tendsto H smallD (𝓝 1))
    (he : ∀ᶠ D in smallD, (t D).w = (p D).w*H D^2 ∧
      ((t D).s-(p D).s)*lower D d (p D) (t D) =
        (p D).w*((H D-1)*(D-H D)+d*((t D).c-H D^2*(p D).c))) :
    ∀ᶠ D in smallD, Guards D R (s+d) (letter D d (H D) (p D) (t D)) := by
  have hl : Tendsto (fun D => lower D d (p D) (t D)) smallD (𝓝 0) := by
    simpa [lower] using (ht.tail.mul ((hp.tail.mul_const d).const_add 1)).sub
      (small_limit.mul hp.tail)
  have hu : Tendsto (fun D => upper D d (p D) (t D)) smallD (𝓝 1) := by
    simpa [upper] using (ht.width.mul ((hp.tail.mul_const d).const_add 1)).add (ht.center.mul hl)
  have hn : Tendsto (fun D => ((p D).w*H D)⁻¹) smallD (𝓝 1) := by
    simpa using (hp.width.mul hh).inv₀ (by simp)
  have hs := small_limit.sub (ht.tail.mul_const d)
  refine guard_limit (F := fun D => letter D d (H D) (p D) (t D)) hR hξ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [he,hp.width.eventually_ne one_ne_zero,hh.eventually_ne one_ne_zero]
      with D h w h'
    exact letter_spec w h' h.1 h.2
  · simpa [letter] using hn.mul hu
  · have ha := hn.mul ((hp.width.mul ((ht.center.mul hs).sub (ht.width.mul_const d))).sub
      (hp.center.mul hu))
    simpa [letter,sub_eq_add_neg,add_comm] using ha
  · simpa [letter] using hn.mul hl
  · simpa [letter] using hn.mul ((hp.width.mul hs).sub (hp.center.mul hl))

theorem Approaches.regular (hp : Approaches p s) :
    ∀ᶠ D in smallD, (p D).w ≠ 0 ∧ ∀ z, |z| ≤ 8*D →
      1+(p D).c*z ≠ 0 ∧ Near s ((p D).val z) := by
  have h₁ := (hp.center.sub_const s).abs
  simp only [sub_self,abs_zero] at h₁
  filter_upwards [hp.width.eventually_ne one_ne_zero, hp.tail.abs.eventually
      (gt_mem_nhds (show |(0:ℚ)| < 1 by norm_num)),hp.width.abs.eventually
      (gt_mem_nhds (show |(1:ℚ)| < 2 by norm_num)),h₁.eventually
      (gt_mem_nhds (by norm_num : (0:ℚ)<1/8)),small_limit.eventually
      (gt_mem_nhds (by norm_num : (0:ℚ)<1/256))] with D hw hc hb hs hd
  refine ⟨hw,fun z hz => ?_⟩
  change D < 1/256 at hd
  change |(p D).c| < 1 at hc
  change |(p D).w| < 2 at hb
  change |(p D).s-s| < 1/8 at hs
  have hq : 1/2 < 1+(p D).c*z := by
    have := mul_le_mul_of_nonneg_right hc.le (abs_nonneg z)
    rw [← abs_mul] at this
    linarith [neg_le_abs ((p D).c*z)]
  have hh : |(p D).w*z/(1+(p D).c*z)| < 1/8 := by
    rw [abs_div,abs_mul,abs_of_pos (by linarith : 0 < 1+(p D).c*z),div_lt_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_right hb.le (abs_nonneg z)]
  refine ⟨by linarith,?_⟩
  unfold Near Chart.val
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem Approaches.safe (hp : Approaches p s) :
    ∀ᶠ D in smallD, ∀ z, |z| ≤ 8 → 1+(p D).c*z ≠ 0 := by
  filter_upwards [hp.tail.abs.eventually
    (gt_mem_nhds (show |(0:ℚ)| < 1/16 by norm_num))] with D hc
  change |(p D).c| < 1/16 at hc
  intro z hz
  have hh := mul_le_mul_of_nonneg_right hc.le (abs_nonneg z)
  rw [← abs_mul] at hh
  linarith [neg_le_abs ((p D).c*z)]

end Letters
end OpenLoop
end
