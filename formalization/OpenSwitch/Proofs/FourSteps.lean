module

public import OpenSwitch.Proofs.Packet

/-!
Realize a guarded projective transition using four planar letters at sufficiently small scale.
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

variable {t d k : ℚ} {A B : ℚ → ℚ}

def w₁ (k D : ℚ) := 1+2*k*D
def w₃ (k D : ℚ) := 1+6*k*D^2
def w₂ (k D : ℚ) := (w₁ k D*w₃ k D)⁻¹
def r₂ (k D : ℚ) := -(2*k+6*k*D+12*k^2*D^2)*w₂ k D

def offset₁ (k d a D : ℚ) :=
  (2*k*(D-w₁ k D)+d*(1+w₁ k D^2*D^3*a))/(1-D^4*a*d+D^4*a)
def offset₂ (k D : ℚ) := r₂ k D*(D-w₂ k D)/(2-D)
def offset₃ (k b D : ℚ) := 6*k*(D-w₃ k D)/(D*b-2)

def chart₁ (s d k a D : ℚ) : Chart :=
  ⟨s+offset₁ k d a D,w₁ k D^2,D⟩
def chart₂ (s d k a D : ℚ) : Chart :=
  let p := chart₁ s d k a D
  ⟨p.s+p.w*offset₂ k D,p.w*w₂ k D^2,2*D⟩
def chart₃ (s d k a b D : ℚ) : Chart :=
  let u := chart₂ s d k a D
  ⟨u.s+u.w*offset₃ k b D,1,D^3*b⟩

theorem w₁_lim (k : ℚ) : Tendsto (w₁ k) smallD (𝓝 1) := by
  unfold w₁
  simpa using! (small_limit.const_mul (2*k)).const_add 1
theorem w₃_lim (k : ℚ) : Tendsto (w₃ k) smallD (𝓝 1) := by
  unfold w₃
  simpa using! ((small_limit.pow 2).const_mul (6*k)).const_add 1
theorem w₂_lim (k : ℚ) : Tendsto (w₂ k) smallD (𝓝 1) := by
  unfold w₂
  simpa using! ((w₁_lim k).mul (w₃_lim k)).inv₀ (by simp)
theorem r₂_lim (k : ℚ) : Tendsto (r₂ k) smallD (𝓝 (-(2*k))) := by
  unfold r₂
  simpa using! ((((small_limit.const_mul (6*k)).const_add (2*k)).add
    ((small_limit.pow 2).const_mul (12*k^2))).neg.mul (w₂_lim k))

set_option maxHeartbeats 600000 in
theorem packet_exists (s t d k : ℚ)
    (hR : 4 < R) (hξ : ∀ i, 2*|place (s+d) k i| < R)
    (ha : Tendsto A smallD (𝓝 x)) (hb : Tendsto B smallD (𝓝 y)) :
    ∀ᶠ D in smallD, ∃ L, Spans D R s t d k (A D) (B D) L := by
  let p := fun D => chart₁ s d k (A D) D
  let u := fun D => chart₂ s d k (A D) D
  let v := fun D => chart₃ s d k (A D) (B D) D
  have h₁ := w₁_lim k
  have h₂ := w₂_lim k
  have h₃ := w₃_lim k
  have h₀ := small_limit
  have hl : Approaches (fun D => lastChart D t (B D)) t :=
    ⟨tendsto_const_nhds,tendsto_const_nhds,by simpa using! ((h₀.pow 4).mul hb)⟩
  have hf : Approaches (fun D => firstChart D s (A D)) s :=
    ⟨tendsto_const_nhds,tendsto_const_nhds,by simpa using! ((h₀.pow 4).neg.mul ha)⟩
  have ha' := (h₀.pow 4).mul ha
  have hd₁ : Tendsto (fun D => 1-D^4*A D*d+D^4*A D) smallD (𝓝 1) := by
    simpa using! ((tendsto_const_nhds (x := (1:ℚ))).sub (ha'.mul_const d)).add ha'
  have hd₂ : Tendsto (fun D => 2-D) smallD (𝓝 2) := by
    simpa using! (tendsto_const_nhds (x := (2:ℚ))).sub h₀
  have hd₃ : Tendsto (fun D => D*B D-2) smallD (𝓝 (-2)) := by
    simpa using! (h₀.mul hb).sub_const 2
  have hp : Approaches p (s+d-2*k) := by
    refine ⟨?_,by simpa using! (h₁.pow 2),h₀⟩
    have ht := (((h₀.sub h₁).const_mul (2*k)).add
      (((((h₁.pow 2).mul (h₀.pow 3)).mul ha).const_add 1).const_mul d)).div hd₁ one_ne_zero
    convert! ht.const_add s using 2
    ring
  have hu : Approaches u (s+d-k) := by
    refine ⟨?_,by simpa using! (hp.width.mul (h₂.pow 2)),by simpa using! h₀.const_mul 2⟩
    have ht := ((r₂_lim k).mul (h₀.sub h₂)).div hd₂ (by norm_num)
    convert! hp.center.add (hp.width.mul ht) using 2
    ring
  have hv : Approaches v (s+d+2*k) := by
    refine ⟨?_,tendsto_const_nhds,by simpa using! (h₀.pow 3).mul hb⟩
    have ht := ((h₀.sub h₃).const_mul (6*k)).div hd₃ (by norm_num)
    convert! hu.center.add (hu.width.mul ht) using 2
    ring
  refine make_packet hp hu hv hf hl h₁ h₂ h₃ ?_ ?_ ?_ ?_
  · apply letter_limit hR (hξ 0) hf hp h₁
    filter_upwards [hd₁.eventually_ne one_ne_zero] with D hd
    refine ⟨by simp [p,chart₁],?_⟩
    change 1-D^4*A D*d+D^4*A D ≠ 0 at hd
    simp only [p,chart₁,lower,offset₁,add_sub_cancel_left,one_mul]
    rw [div_mul_eq_mul_div,div_eq_iff hd]
    unfold w₁
    ring
  · rw [show s+d-2*k = (s+d-2*k)+0 by ring]
    apply letter_limit (d := 0) hR _ hp hu h₂
    · filter_upwards [h₁.eventually_ne one_ne_zero,h₃.eventually_ne one_ne_zero,
        hd₂.eventually_ne (by norm_num : (2:ℚ) ≠ 0)] with D ha₁ ha₃ hd
      refine ⟨rfl,?_⟩
      have hj : w₂ k D-1 = D*r₂ k D := by
        unfold r₂ w₂
        field_simp; unfold w₁ w₃; ring
      change 2-D ≠ 0 at hd
      simp only [u,chart₂,p,chart₁,lower,add_sub_cancel_left,mul_zero,add_zero,zero_mul,
        offset₂,hj]
      field_simp [hd]
    · simpa [place] using hξ 1
  · rw [show s+d-k = (s+d-k)+0 by ring]
    apply letter_limit (d := 0) hR _ hu hv h₃
    · filter_upwards [h₁.eventually_ne one_ne_zero,h₃.eventually_ne one_ne_zero,
        hd₃.eventually_ne (by norm_num : (-2:ℚ) ≠ 0)] with D ha₁ ha₃ hd
      constructor
      · simp only [v,chart₃,u,chart₂,chart₁,w₂]
        field_simp
      · change D*B D-2 ≠ 0 at hd
        simp only [v,chart₃,u,chart₂,lower,add_sub_cancel_left,mul_zero,add_zero,zero_mul,
          offset₃]
        field_simp [hd]
        unfold w₃
        ring
    · simpa [place] using hξ 2
  · rw [show s+d+2*k = (s+d+2*k)+0 by ring]
    apply letter_limit (d := 0) hR _ hv hl tendsto_const_nhds
    · exact Eventually.of_forall fun D => by
        constructor
        · simp [v,chart₃]
        · simp only [lower,v,chart₃]; ring
    · simpa [place] using hξ 3

end Letters
end OpenLoop
end
