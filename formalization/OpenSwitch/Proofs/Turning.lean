module

public import OpenSwitch.Proofs.PlaneFlow
public import Mathlib.Topology.UnitInterval
/-! Traversing an oriented projective segment by a finite listed word. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Plane

variable {L : Family m 2} {A B : Mat 2} {x y : Vec 2} {t s : ℝ}

theorem state_deriv (A : Mat 2) (x : Vec 2) (t : ℝ) :
    HasDerivAt (fun r => (flow A r).mulVec x) (A.mulVec ((flow A t).mulVec x)) t := by
  rw [Matrix.mulVec_mulVec]
  exact (act x).hasFDerivAt.comp_hasDerivAt t (flow_deriv A t)

theorem advance {σ : ℝ} (h : 0 < σ * angular A x) :
    ∃ T : ℝ, 0 < T ∧ 0 < σ * area x ((flow A T).mulVec x) := by
  let f := fun t => σ * area x ((flow A t).mulVec x)
  have hd : HasDerivAt f (σ * angular A x) 0 := by
    have h₀ := state_deriv A x 0
    rw [flow_zero,Matrix.one_mulVec,hasDerivAt_pi] at h₀
    exact (((h₀ 1).const_mul (x 0)).fun_sub ((h₀ 0).const_mul (x 1))).const_mul σ
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t⁻¹ * f t := by
    have hf : f 0 = 0 := by simp [f,area,mul_comm]
    simpa only [zero_add,hf,sub_zero,smul_eq_mul] using
      hd.tendsto_slope_zero_right.eventually (lt_mem_nhds h)
  obtain ⟨T,hT,he⟩ := (eventually_mem_nhdsWithin.and he).exists
  exact ⟨T,hT,pos_of_mul_pos_right he (inv_nonneg.mpr (le_of_lt hT))⟩

def Reaches (L : Family m 2) (x y : Vec 2) : Prop :=
  ∃ w, Legal L .listed .free w ∧ ∃ c : ℝ, (endpoint w).mulVec x = c • y

theorem Reaches.refl (L : Family m 2) (x : Vec 2) : Reaches L x x :=
  ⟨[],legal_nil,1,by simp⟩

theorem Reaches.trans {z : Vec 2} (h : Reaches L x y) (g : Reaches L y z) :
    Reaches L x z := by
  obtain ⟨w,hw,a,ha⟩ := h
  obtain ⟨v,hv,b,hb⟩ := g
  exact ⟨w++v,legal_append.mpr ⟨hw,hv⟩,a*b,by
    rw [endpoint_append,← Matrix.mulVec_mulVec,ha,Matrix.mulVec_smul,hb,mul_smul]⟩

theorem reach_hold {σ T : ℝ} (i : Fin m) (hy : y ≠ 0) (ht : 0 < T)
    (h₀ : σ * area y x < 0) (h₁ : 0 < σ * area y ((flow (L i) T).mulVec x)) :
    Reaches L x y := by
  let f := fun t => σ * area y ((flow (L i) t).mulVec x)
  have hc : Continuous f := by
    have h := (flow_contDiff (L i)).continuous
    unfold f area; fun_prop
  have hf : f 0 < 0 := by simpa [f] using h₀
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f T) from ⟨hf.le,h₁.le⟩)
  have hr' : 0 < r := hr.1.lt_of_ne (fun h => hf.ne (h.symm ▸ he))
  have hσ : σ ≠ 0 := by intro he; simp [he] at h₀
  refine ⟨[(r,L i)],legal_cons.mpr ⟨⟨⟨hr',trivial⟩,i,rfl⟩,legal_nil⟩,?_⟩
  rw [endpoint_cons,endpoint_nil,one_mul]
  exact area_zero hy ((mul_eq_zero.mp he).resolve_left hσ)

def segment (x y : Vec 2) (s : ℝ) := (1-s) • x + s • y

theorem segment_area (x y : Vec 2) (s t : ℝ) :
    area (segment x y s) (segment x y t) = (t-s)*area x y := by
  simp [area,segment]
  ring

theorem segment_ne (h : area x y ≠ 0) (s : ℝ) : segment x y s ≠ 0 := by
  intro he
  have he' := segment_area x y s (s+1)
  rw [he] at he'
  apply h
  simpa [area] using he'.symm

abbrev Domain := Icc (0:ℝ) 1

theorem reach_oriented {σ : ℝ} (hσ : 0 < σ * area x y)
    (hL : ∀ z, z ≠ 0 → ∃ i, 0 < σ * angular (L i) z) : Reaches L x y := by
  let p : Domain → Vec 2 := fun s => segment x y s
  have hp : Continuous p := by unfold p segment; fun_prop
  have hn (s : Domain) : p s ≠ 0 := segment_ne (right_ne_zero_of_mul hσ.ne') _
  have hloc (s : Domain) : ∃ U : Set Domain, IsOpen U ∧ s ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, a ≤ b → Reaches L (p a) (p b) := by
    obtain ⟨i,hi⟩ := hL (p s) (hn s)
    obtain ⟨T,hT,he⟩ := advance hi
    let f := fun q : Domain × Domain => σ * area (p q.2) ((flow (L i) T).mulVec (p q.1))
    have hc : Continuous f := by unfold f area; fun_prop
    have he' : {q | 0 < f q} ∈ 𝓝 (s,s) := hc.continuousAt (lt_mem_nhds he)
    obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp he'
    obtain ⟨U,hU,hUo,hs⟩ := mem_nhds_iff.mp (inter_mem hu hv)
    refine ⟨U,hUo,hs,fun a ha b hb hab => ?_⟩
    rcases hab.eq_or_lt with rfl|hab
    · exact .refl _ _
    apply reach_hold (σ := σ) i (hn b) hT _ (h (show (a,b) ∈ u ×ˢ v from ⟨(hU ha).1,(hU hb).2⟩))
    unfold p
    rw [segment_area,mul_left_comm]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hab) hσ
  choose U ho hs hr using hloc
  obtain ⟨t,h0,ht,⟨N,hN⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc zero_le_one ho
    (fun s _ => mem_iUnion.mpr ⟨s,hs s⟩)
  have hpath (n : ℕ) : Reaches L (p (t 0)) (p (t n)) := by
    induction n with
    | zero => exact .refl _ _
    | succ n ih =>
      obtain ⟨i,hi⟩ := hsub n
      have hl := ht (Nat.le_succ n)
      exact ih.trans (hr i _ (hi ⟨le_rfl,hl⟩) _ (hi ⟨hl,le_rfl⟩) hl)
  simpa [p,segment,h0,hN N le_rfl] using hpath N

theorem reach (hL : CanTurn L) (h : area x y ≠ 0) : Reaches L x y := by
  obtain ⟨σ,hs,hL⟩ := hL
  have hn : σ ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  rcases lt_or_gt_of_ne (mul_ne_zero hn h) with hl|hl
  · have h' : 0 < σ * area x (-y) := by
      unfold area at hl ⊢; simp only [Pi.neg_apply]; linarith
    obtain ⟨w,hw,c,hc⟩ := reach_oriented h' hL
    exact ⟨w,hw,-c,by rw [hc,smul_neg,neg_smul]⟩
  · exact reach_oriented hl hL

end Plane
end OpenLoop
end
