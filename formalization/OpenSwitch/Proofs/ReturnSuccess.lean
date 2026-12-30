module

public import OpenSwitch.Proofs.RankOne
/-! Stabilizing long returns and reduction of commuting products to two holds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {D L : Family m d} {X : Mat d} {u f : Vec d} {b θ : ℝ} {a : Control} {c : Timing}
  {w : Word d}

theorem return_tendsto (h : gain f 1 u = 1) (hb : 0 < b) :
    Tendsto (flow (back b u f)) atTop (𝓝 (outer u f)) := by
  have ht : Tendsto (fun t : ℝ => Real.exp (-b*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  have hs := (ht.smul (tendsto_const_nhds (x := (1:Mat d)))).add
    ((ht.const_sub 1).smul (tendsto_const_nhds (x := outer u f)))
  rw [zero_smul,sub_zero,one_smul,zero_add] at hs
  exact hs.congr' ((eventually_ge_atTop 0).mono fun t ht => (flow_back h b ht).symm)

theorem rank_contract (hg : |gain f X u| < 1) :
    ∃ k : ℕ, 0 < k ∧ ‖(outer u f * X)^k‖ < 1 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hg).mul_const ‖outer u f * X‖
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨k+1,k.succ_pos,?_⟩
  rw [rank_pow,norm_smul,Real.norm_eq_abs,abs_pow]
  exact hk

theorem continuous_dilate (w : Word d) : Continuous (fun θ => endpoint (dilate θ w)) := by
  induction w with
  | nil => simp [dilate,continuous_const]
  | cons a w ih =>
    simp only [dilate,List.map_cons,endpoint_cons] at ih ⊢
    exact ih.mul ((flow_contDiff _).continuous.comp (continuous_id.mul continuous_const))

@[simp] theorem dilate_one (w : Word d) : dilate 1 w = w := by
  simp [dilate]

@[simp] theorem dilate_zero (w : Word d) : endpoint (dilate 0 w) = 1 := by
  induction w with
  | nil => simp [dilate]
  | cons a w ih => simpa [dilate] using ih

theorem Legal.dilate_free (hw : Legal D a c w) (hθ : 0 < θ) : Legal D a .free (dilate θ w) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact ⟨⟨mul_pos hθ (hw _ hy).1.1,trivial⟩,(hw _ hy).2⟩

theorem shrink_gain (h : gain f 1 u = 1) (hg : gain f (endpoint w) u < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ |gain f (endpoint (dilate θ w)) u| < 1 := by
  by_cases h' : -1 < gain f (endpoint w) u
  · exact ⟨1,one_pos,le_rfl,by simpa only [dilate_one] using (abs_lt.mpr ⟨h',hg⟩)⟩
  have hc := (continuous_gain f u).comp (continuous_dilate w)
  obtain ⟨θ,⟨h₀,h₁⟩,he⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn
    (a := 0) (show (0:ℝ) ∈ Icc (gain f (endpoint (dilate 1 w)) u)
      (gain f (endpoint (dilate 0 w)) u) from by
        rw [dilate_one,dilate_zero,h]; exact ⟨by linarith,zero_le_one⟩)
  change gain f (endpoint (dilate θ w)) u = 0 at he
  refine ⟨θ,lt_of_le_of_ne h₀ ?_,h₁,by simp only [he,abs_zero,zero_lt_one]⟩
  intro he'
  rw [← he',dilate_zero,h] at he
  exact one_ne_zero he

theorem Commuting.sum_commutes (h : Commuting D) (hw : Legal D .listed c w) (i : Fin m) :
    Commute (firstOrder w) (D i) := by
  induction w with
  | nil => rw [firstOrder_nil]; exact Commute.zero_left _
  | cons a w ih =>
    obtain ⟨⟨_,j,he⟩,hw⟩ := legal_cons.mp hw
    rw [firstOrder_cons,he]
    exact ((show Commute (D j) (D i) from h _ _).smul_left _).add_left (ih hw)

theorem Commuting.compress (h : Commuting D) (hw : Legal D .listed c w) :
    endpoint w = NormedSpace.exp (firstOrder w) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨⟨_,i,hi⟩,hw⟩ := legal_cons.mp hw
    rw [endpoint_cons,hi,ih hw,firstOrder_cons,hi,add_comm,
      Matrix.exp_add_of_commute _ _ ((h.sum_commutes hw i).smul_right _)]
    rfl

theorem Commuting.one_hold (h : Commuting D) (hm : 0 < m) (hw : Legal D .listed c w)
    (ht : 0 < elapsed w) : ∃ p, Simplex p ∧ endpoint w = flow (mix D p) (elapsed w) := by
  obtain ⟨A,ha,hp⟩ := hw.extend hm
  obtain ⟨K,hK⟩ := ha.hasBound
  have hi := hp.integral hK le_rfl hw
  rw [zero_add] at hi
  obtain ⟨p,hp',he⟩ := ha.average le_rfl ht
  exact ⟨p,hp',by rw [h.compress hw,← hi,he,sub_zero]; rfl⟩

variable [NeZero d]

theorem long_return (h : gain f 1 u = 1) (hb : 0 < b) (hw : Legal L a c w)
    (ha : Allowed L a (back b u f)) (hg : |gain f (endpoint w) u| < 1) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → Duration c t →
      GoodPeriod L a c (w ++ [(t,back b u f)]) := by
  obtain ⟨k,hk,hc⟩ := rank_contract hg
  have hl := (((return_tendsto h hb).mul_const (endpoint w)).pow k).norm
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hc))
  refine ⟨T,fun t ht hd => ?_⟩
  have hw' : Legal L a c (w ++ [(t,back b u f)]) := legal_append.mpr ⟨hw,legal_cons.mpr ⟨⟨hd,ha⟩,legal_nil⟩⟩
  apply (hw'.period_iff (hw'.pos (by simp))).mpr
  rw [endpoint_append,endpoint_cons,endpoint_nil,one_mul]
  exact radius_lt_one_iff.mpr ⟨k,hk,hT _ ht⟩

theorem long_free (h : gain f 1 u = 1) (hb : 0 < b) (hw : Legal L a .free w)
    (ha : Allowed L a (back b u f)) (hg : |gain f (endpoint w) u| < 1) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → GoodPeriod L a .free (w ++ [(t,back b u f)]) := by
  obtain ⟨T,hT⟩ := long_return h hb hw ha hg
  exact ⟨max T 1,lt_max_of_lt_right zero_lt_one,fun t ht =>
    hT t (le_trans (le_max_left _ _) ht)
      ⟨(lt_max_of_lt_right zero_lt_one).trans_le ht,trivial⟩⟩


theorem two_commuting (hm : 0 < m) (h : gain f 1 u = 1) (hb : 0 < b) (hc : Commuting D)
    (hs : Stable (appendMode D (back b u f)) .hull .free) :
    TwoHolds D (back b u f) .free := by
  have hn : ¬∀ w, Legal D .listed .free w → 1 ≤ gain f (endpoint w) u :=
    fun he => return_obstructs h hb he hs
  push Not at hn
  obtain ⟨w,hw,hg⟩ := hn
  obtain ⟨θ,hθ,_,hg'⟩ := shrink_gain h hg
  have hw' := hw.dilate_free hθ
  have ht := hw'.pos (by
    intro he
    rw [he,endpoint_nil,h,abs_one] at hg'
    exact lt_irrefl _ hg')
  obtain ⟨p,hp,he⟩ := hc.one_hold hm hw' ht
  let t := elapsed (dilate θ w)
  have ha : Allowed D .hull (mix D p) := ⟨p,hp,rfl⟩
  have hl : Legal (appendMode D (back b u f)) .hull .free [(t,mix D p)] :=
    legal_cons.mpr ⟨⟨⟨ht,trivial⟩,ha.append _⟩,legal_nil⟩
  obtain ⟨T,_,hT⟩ := long_free h hb hl (Allowed.last _ _ _) (by
    rw [endpoint_cons,endpoint_nil,one_mul]; exact he ▸ hg')
  exact ⟨p,t,T,hp,hT T le_rfl⟩

end OpenLoop
end
