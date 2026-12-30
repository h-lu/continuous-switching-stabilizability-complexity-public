module

public import OpenSwitch.Proofs.Turning
/-! A long hold followed by a transfer between the two eigenlines. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Plane

variable {L : Family m 2} {A B : Mat 2} {x y : Vec 2} {t s : ℝ}

theorem radius_lt_of_small (h : |A.trace| + |A.det| < 1) : radius A < 1 := by
  obtain ⟨z,hz,he⟩ := radius_witness A
  rw [he]
  by_contra! hh
  have hsq : z^2 = (A.trace:ℂ) * z - A.det := by linear_combination characteristic.mp hz
  have hn : ‖z‖^2 ≤ |A.trace| * ‖z‖ + |A.det| := by
    rw [← norm_pow,hsq]
    simpa [norm_mul] using norm_sub_le ((A.trace:ℂ)*z) (A.det:ℂ)
  have h' := mul_lt_mul_of_pos_right h (by linarith : 0 < ‖z‖)
  nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg A.det)]

theorem trace_product {a b : ℝ} (h : area x y ≠ 0) (hx : A.mulVec x = a • x)
    (hy : A.mulVec y = b • y) (hw : ∃ c : ℝ, B.mulVec x = c • y) (ht : 0 ≤ t) :
    (B * flow A t).trace = inBasis x y B 1 1 * Real.exp (b*t) := by
  obtain ⟨c,hc⟩ := hw
  obtain ⟨hl,hr,hb⟩ := eigen_coordinates h hx hy
  have h0 : inBasis x y B 0 0 = 0 := by
    apply mul_left_cancel₀ h
    rw [top_left h,hc]
    simp [area]; ring
  obtain ⟨hf,hff⟩ := tri_flow _ hl ht
  rw [← trace_basis h,inBasis_mul h,inBasis_flow h,Matrix.trace_fin_two]
  simp [Matrix.mul_apply,Fin.sum_univ_two,h0,hf,hff,tri_upper _ hr ht,hb]

theorem trace_stable (hm : 0 < m) (hc : CanTurn L) (i : Fin m) (ht : (L i).trace < 0) :
    Stable L .listed .free := by
  by_cases hn : abscissa (L i) < 0
  · exact Static.stable_free hm ⟨_,allowed_index L .hull i,hurwitz_iff.mpr hn⟩ _
  obtain ⟨a,b,x,y,hx,hy,hxe,hye,ha,hb,_⟩ := real_pair ht (le_of_not_gt hn)
  have h := area_eigen hx hy hxe hye (by linarith)
  obtain ⟨w,hw,hc'⟩ := reach hc h
  have decay (a c : ℝ) (ha : a < 0) :
      Tendsto (fun t : ℝ => |c * Real.exp (a*t)|) atTop (𝓝 0) := by
    have h' : Tendsto (fun t : ℝ => Real.exp (a*t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
    simpa using (h'.const_mul c).abs
  have hlim := (decay b (inBasis x y (endpoint w) 1 1) hb).add
    (decay (L i).trace (endpoint w).det ht)
  obtain ⟨t,ht',hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually (gt_mem_nhds (show (0:ℝ)+0 < 1 by norm_num)))).exists
  have hl : Legal L .listed .free ((t,L i)::w) :=
    legal_cons.mpr ⟨⟨⟨ht',trivial⟩,i,rfl⟩,hw⟩
  apply GoodPeriod.stable ((hl.period_iff (hl.pos (by simp))).mpr _)
  rw [endpoint_cons]
  apply radius_lt_of_small
  rw [trace_product h hxe hye hc' ht'.le,Matrix.det_mul,det_flow _ ht'.le]
  exact hsmall

theorem can_translate (hc : CanTurn L) (r : ℝ) : CanTurn (translate r L) := by
  obtain ⟨σ,hσ,h⟩ := hc
  refine ⟨σ,hσ,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := h x hx
  refine ⟨i,?_⟩
  have he : angular (translate r L i) x = angular (L i) x := by
    simp [angular,translate,Matrix.add_mulVec,Matrix.smul_mulVec]
    ring
  rwa [he]

theorem turn_le (hm : 0 < m) (hc : CanTurn L) (i : Fin m) :
    optimal L .listed .free ≤ (L i).trace / 2 := by
  by_contra! h
  have ht : (translate (-optimal L .listed .free) L i).trace < 0 := by
    rw [translate,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one]
    norm_num; linarith
  have hs := trace_stable hm (can_translate hc _) i ht
  rw [stable_iff_optimal (c := .free) hm trivial,optimal_translate hm] at hs
  linarith

theorem turn_least (hm : 0 < m) (hc : CanTurn L) : IsLeast (planarCandidates L)
    (optimal L .listed .free) := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun i => (L i).trace / 2) Finset.univ_nonempty
  rw [planarCandidates,ite_eq_left hc]
  exact ⟨⟨i,le_antisymm (turn_le hm hc i) (trace_lower hm L (fun j => hi _ (Finset.mem_univ j)))⟩,
    by rintro _ ⟨j,rfl⟩; exact turn_le hm hc j⟩

end Plane
end OpenLoop
end
