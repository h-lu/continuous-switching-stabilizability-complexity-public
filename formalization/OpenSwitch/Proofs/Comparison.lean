module

public import OpenSwitch.Proofs.ComparePaths
/-! The optimal exponent of a symmetric arrow family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem Fundamental.growth_ge [NeZero d] {A : Signal d} {F : ℝ → Signal d} {K : ℝ}
    (hf : Fundamental A F) (ha : Coeff A K)
    {C b : ℝ} (hC : 0 < C) (h : ∀ᶠ t : ℝ in atTop, Real.exp (b*t) ≤ C * ‖F 0 t‖) :
    b ≤ growth F := by
  refine le_limsup_of_le (hf.rate_above ha) ?_
  intro c hc
  have hlim : Tendsto (fun t : ℝ => c + Real.log C / t) atTop (𝓝 c) := by
    simpa using (show Tendsto (fun t : ℝ => Real.log C / t) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id).const_add c
  refine ge_of_tendsto hlim ?_
  filter_upwards [h,hc,eventually_gt_atTop 0] with t ht hc' ht'
  have hpos := hf.norm_pos ha le_rfl ht'.le
  rw [← Real.log_le_log_iff (Real.exp_pos _) (mul_pos hC hpos),Real.log_exp,
    Real.log_mul hC.ne' hpos.ne'] at ht
  rw [div_le_iff₀ ht'] at hc'
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ ht']
  linarith

theorem Fundamental.state_le {A : Signal d} {F : ℝ → Signal d} (hf : Fundamental A F)
    {x : ℝ → Vec d} {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    (hx : Solves A s x) (i : Fin d) : x t i ≤ ‖F s t‖ * length₂ (x s) := by
  refine (le_abs_self _).trans ((abs_le_length _ _).trans ?_)
  rw [(hf s hs).2.2 _ ht x hx]
  exact length_mulVec_le _ _

variable {M : Mat n} {a b t : ℝ} {q z : ℝ → Vec n} {p : Vec n} {y : ℝ → ℝ}
  {A : Signal (n+1)} {u : Control} {c : Timing}

theorem const_path (hM : Symmetric M) (a b : ℝ) (hp : Simplex p) :
    ∃ z y, z 0 = 0 ∧ y 0 = 1 ∧ ∀ t, 0 ≤ t →
      ArrowPath M a b (fun _ => p) z y 0 t ∧
      y t = flow (arrow M a b p) t (Fin.last n) (Fin.last n) := by
  have ha := const_coeff (arrow M a b p)
  have hf := ha.fundamental
  obtain ⟨x,hx,hx₀⟩ := (hf 0 le_rfl).1 (unit (Fin.last n))
  obtain ⟨z,hz,h⟩ := lift_unit hM ha (q := fun _ => p) (fun _ _ => ⟨hp,rfl⟩) hx hx₀
  refine ⟨z,fun r => x r (Fin.last n),hz,by simp [hx₀,unit],fun t ht => ⟨h t ht,?_⟩⟩
  dsimp only
  rw [(hf 0 le_rfl).2.2 _ ht _ hx,hf.hold ha le_rfl ht (arrow M a b p) (fun _ _ => rfl),
    sub_zero,hx₀,mul_unit]

theorem Admissible.parameters (ha : Admissible (arrows M a b) u c A) :
    ∃ q : ℝ → Vec n, ∀ r, 0 ≤ r → Simplex (q r) ∧ A r = arrow M a b (q r) := by
  have h (r : ℝ) : ∃ p, 0 ≤ r → Simplex p ∧ A r = arrow M a b p := by
    by_cases hr : 0 ≤ r
    · obtain ⟨p,hp⟩ := (hull_arrows M a b _).mp ((ha.2.1 r hr).hull)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun H => (hr H).elim⟩
  exact Classical.axiomOfChoice h

theorem Admissible.compares (ha : Admissible (arrows M a b) u c A)
    (hn : 0 < n) (hM : Symmetric M) (hab : b ≤ a) (hp : Minimizer M p)
    (hh : 0 ≤ minimumQ M) : Compares A (arrow M a b p) := by
  obtain ⟨q,hq⟩ := ha.parameters
  obtain ⟨K,hK⟩ := ha.hasBound
  obtain ⟨w,v,hw,hv,H⟩ := const_path hM a b hp.1
  refine ⟨(ha.fundamental 0 le_rfl).1,fun x hx hx₀ t ht => ?_⟩
  obtain ⟨z,hz,h⟩ := lift_unit hM hK hq hx hx₀
  rw [← (H t ht).2]
  refine (h t ht).compare (H t ht).1 ht hM hM hab hz (by simp [hx₀,unit])
    hw hv (hp.2.symm ▸ hh) ?_
  intro r _ hzr
  rw [hp.2]
  exact quad_ge_scaled (fun u hu => (minimumQ_least hn M).2 ⟨u,hu,rfl⟩) hzr

theorem arrow_signal (M : Mat n) (a b : ℝ) (hq : AEMeasurable q (volume.restrict (Ici 0)))
    (hs : ∀ t, 0 ≤ t → Simplex (q t)) :
    Admissible (arrows M a b) .hull .free (fun t => arrow M a b (q t)) :=
  ⟨(continuous_arrow M a b).measurable.comp_aemeasurable hq,
    fun r hr => (hull_arrows M a b _).mpr ⟨q r,hs r hr,rfl⟩,Or.inl rfl⟩


theorem arrow_lower (hn : 0 < n) (hM : Symmetric M) (hab : b ≤ a) (hp : Minimizer M p)
    (hh : 0 ≤ minimumQ M) (u : Control) (c : Timing) :
    root a b (minimumQ M) ≤ optimal (arrows M a b) u c := by
  apply (rates_glb hn _ _ _).2
  rintro _ ⟨A,F,ha,hf,rfl⟩
  obtain ⟨K,hK⟩ := ha.hasBound
  obtain ⟨x,hx,hx₀⟩ := (hf 0 le_rfl).1 (unit (Fin.last n))
  obtain ⟨z,y,hz,hy,H⟩ := const_path hM a b hp.1
  refine hf.growth_ge hK (C := 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h₁ := ((ha.compares hn hM hab hp hh).2 x hx hx₀ t ht).2
  have h₂ := hf.state_le le_rfl ht hx (Fin.last n)
  rw [hx₀,unit_length,mul_one] at h₂
  rw [← hp.2]
  exact ((H t ht).1.lower_exp ht hM hab hz hy (hp.2.symm ▸ hh)).trans
    (mul_le_mul_of_nonneg_left (((H t ht).2.le.trans h₁).trans h₂) (by norm_num))

theorem arrow_optimal (hn : 0 < n) (hM : Symmetric M) (hab : b ≤ a) (hp : Minimizer M p)
    (hh : 0 ≤ minimumQ M) :
    abscissa (arrow M a b p) = root a b (minimumQ M) ∧
    AttainedBy (arrows M a b) (arrow M a b p) (root a b (minimumQ M)) ∧
    ∀ u, optimal (arrows M a b) u .free = root a b (minimumQ M) := by
  have hi := (hull_arrows M a b _).mpr ⟨p,hp.1,rfl⟩
  have hs : abscissa (arrow M a b p) ≤ root a b (minimumQ M) := by
    rw [← hp.2]
    exact arrow_abscissa_le hab (hp.2.symm ▸ hh)
  have hu (u) := hi.optimal_le hn u
  have hl (u) := arrow_lower hn hM hab hp hh u .free
  have he := le_antisymm hs ((hl .hull).trans (hu .hull))
  have ha : Admissible (arrows M a b) .hull .free (fun _ => arrow M a b p) :=
    Allowed.const (u := .hull) hi _
  refine ⟨he,⟨ha,_,ha.fundamental,(const_growth _ ha.fundamental).trans he,
    le_antisymm (hl _) ((hu _).trans hs)⟩,fun u => le_antisymm ((hu u).trans hs) (hl u)⟩

theorem arrow_test (hn : 0 < n) (hM : Symmetric M) (hab : b ≤ a) (hb : 0 < b) :
    (Static (arrows M a b) ↔ minimumQ M < a*b) ∧
    ∀ u, Stable (arrows M a b) u .free ↔ minimumQ M < a*b := by
  obtain ⟨p,hp⟩ := minimizer_exists hn M
  have hs (h : minimumQ M < a*b) : Static (arrows M a b) :=
    ⟨_,(hull_arrows M a b _).mpr ⟨p,hp.1,rfl⟩,arrow_hurwitz hab hb (hp.2.trans_lt h)⟩
  have ht (u) (hu : Stable (arrows M a b) u .free) : minimumQ M < a*b := by
    by_contra! he
    have hh := (mul_pos (hb.trans_le hab) hb).le.trans he
    exact he.not_gt ((root_sign hab hb).mp
      ((arrow_lower hn hM hab hp hh u .free).trans_lt (hu.optimal_neg hn)))
  exact ⟨⟨fun h => ht .hull (h.stable_free hn _),hs⟩,
    fun u => ⟨ht u,fun h => (hs h).stable_free hn u⟩⟩

end OpenLoop
end
