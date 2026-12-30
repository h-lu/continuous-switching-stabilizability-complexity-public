module

public import OpenSwitch.Proofs.ReturnSuccess

/-! A zero rank-one gain gives a quantitative exponent bound at every clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {X Y Z : Mat d} {u f : Vec d} {L : Family m d} {a : Control} {c : Timing}
  {b t : ℝ}

theorem square_perturb (Y : Mat d) (hz : Z^2 = 0) {e : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) :
    ‖(Z + e • Y)^2‖ ≤ e * (‖Z*Y‖ + ‖Y*Z‖ + ‖Y*Y‖) := by
  have hh : (Z + e • Y)^2 = e • (Z*Y + Y*Z + e • (Y*Y)) := by
    rw [pow_two,add_mul,mul_add,mul_add,← pow_two,hz,zero_add,
      mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_add,smul_add]
    abel
  rw [hh,norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    (norm_add_le _ _) ?_)) he
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
  exact mul_le_of_le_one_left (norm_nonneg _) he₁

theorem zero_return_power (h : gain f 1 u = 1) (hb : 0 < b) (hg : gain f X u = 0) :
    ∃ K : ℝ, ∀ t, 0 ≤ t → ‖(flow (back b u f) t * X)^2‖ ≤ Real.exp (-b*t) * K := by
  let Z := outer u f * X
  let Y := X - Z
  refine ⟨‖Z*Y‖ + ‖Y*Z‖ + ‖Y*Y‖,fun t ht => ?_⟩
  have he : flow (back b u f) t * X = Z + Real.exp (-b*t) • Y := by
    rw [flow_back h b ht,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,sub_smul,one_smul]
    unfold Y Z
    rw [smul_sub]; abel
  rw [he]
  exact square_perturb _ (zero_rank_square hg) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) ht))

variable [NeZero d]

theorem Legal.rate_lower {w : Word d} (hm : 0 < m) (hw : Legal L a c w)
    (ht : 0 < elapsed w) :
    Real.exp (optimal L a c * elapsed w) ≤ ‖endpoint w‖ :=
  (Real.le_log_iff_exp_le (endpoint_norm_pos w)).mp ((le_div_iff₀ ht).mp (hw.optimal_le_norm hm ht))

theorem finite_append_square (hm : 0 < m) {T : ℝ} (ht : 0 ≤ T)
    (hx : X ∈ closure (atTime L a c T)) (ha : Allowed L a Y) (hd : Duration c t) :
    Real.exp (optimal L a c * (2*(T+t))) ≤ ‖(flow Y t * X)^2‖ := by
  refine closure_minimal ?_ (isClosed_le continuous_const (show Continuous
    (fun Z => ‖(flow Y t * Z)^2‖) by fun_prop)) hx
  rintro _ ⟨w,hw,he,rfl⟩
  have hl : Legal L a c (w ++ [(t,Y)]) :=
    legal_append.mpr ⟨hw,legal_cons.mpr ⟨⟨hd,ha⟩,legal_nil⟩⟩
  have h₂ := legal_append.mpr ⟨hl,hl⟩
  have he' : elapsed ((w ++ [(t,Y)]) ++ (w ++ [(t,Y)])) = 2*(T+t) := by simp [he,two_mul,add_assoc]
  have hf := h₂.rate_lower hm (by rw [he']; linarith only [ht,hd.1])
  rw [he',endpoint_append,endpoint_append,endpoint_cons,endpoint_nil,one_mul,← pow_two] at hf
  exact hf

theorem zero_gain_rate (hm : 0 < m) (hc : ValidClock c) (h : gain f 1 u = 1) (hb : 0 < b)
    (ha : Allowed L a (back b u f)) (hx : FiniteEndpoint L a c X) (hg : gain f X u = 0) :
    optimal L a c ≤ -b/2 := by
  obtain ⟨K,hK⟩ := zero_return_power h hb hg
  obtain ⟨T,ht,hx'⟩ := hx.fixed_time hm
  let r := optimal L a c
  by_contra! he
  have hr : 0 < 2*r+b := by unfold r; linarith
  obtain ⟨t,ht',hd⟩ := Duration.exists_gt hc ((K - 2*r*T)/(2*r+b))
  have hl := (finite_append_square hm ht hx' ha hd).trans (hK _ hd.1.le)
  change Real.exp (r * (2*(T+t))) ≤ _ at hl
  rw [neg_mul,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _),← Real.exp_add] at hl
  have ha' := (Real.add_one_le_exp _).trans hl
  linarith only [ha',(div_lt_iff₀ hr).mp ht']

end OpenLoop
end
