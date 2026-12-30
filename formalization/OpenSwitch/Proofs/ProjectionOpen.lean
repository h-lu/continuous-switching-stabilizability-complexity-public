module

public import OpenSwitch.Proofs.VerticalOpen

/-!
Use local separation of fiber roots and compactness to retain an open decision region after
projection.

At a fiber root, points just to the left and right can be chosen away from all other roots. A
component of the open region trapped strictly between them would need two distinct boundary
roots. The uniform gap rules this out. Compactness of the unit interval turns the local
exclusions into an exclusion for the whole fiber.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Decision
open Timed


variable {F : Vec (n+1) → ℝ} {V : Set (Vec (n+1))} {u v x r : ℝ} {y : Vec n}

theorem Region.short (hv : Region F V) (hs : Separated (fiber F y) r) (hw : v-u < r)
    (hu : liftPoint u y ∉ V) (hh : liftPoint v y ∉ V) (hx : x ∈ Ioo u v) :
    liftPoint x y ∉ V := by
  intro h
  have h₁ : ∃ t ∈ Icc u x, fiber F y t = 0 := by
    by_contra! he
    exact hu (hv.slide isPreconnected_Icc (right_mem_Icc.mpr hx.1.le) h he _
      (left_mem_Icc.mpr hx.1.le))
  have h₂ : ∃ t ∈ Icc x v, fiber F y t = 0 := by
    by_contra! he
    exact hh (hv.slide isPreconnected_Icc (left_mem_Icc.mpr hx.2.le) h he _
      (right_mem_Icc.mpr hx.2.le))
  obtain ⟨a,⟨hua,hax⟩,ha⟩ := h₁
  obtain ⟨b,⟨hxb,hbv⟩,hb⟩ := h₂
  have he := hs a b ha hb (by rw [abs_of_nonneg (sub_nonneg.mpr (hax.trans hxb))]; linarith)
  have hx' : x = a := le_antisymm (hxb.trans_eq he) hax
  exact fiber_ne (hv.2.1 h) (by rw [hx',ha])

theorem Region.no_visit (hv : Region F V) (hy : box y) (hn : y ∉ above V)
    (hr : 0 < r) (hs : ∀ᶠ z in 𝓝 y, Separated (fiber F z) r) (x : ℝ) :
    (y,x) ∈ interior (liftPair ⁻¹' V)ᶜ := by
  have hout (t : ℝ) (ht : fiber F y t ≠ 0) : (y,t) ∈ outside F V :=
    outside_mem hy ht fun h => hn ⟨t,h⟩
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ p : Vec n × ℝ in 𝓝 (y,x), liftPoint p.2 p.1 ∉ V
  by_cases hx : fiber F y x = 0
  · let u := x - r/3
    let v := x + r/3
    have hux : u < x := by unfold u; linarith
    have hxv : x < v := by unfold v; linarith
    have hw : v-u < r := by unfold u v; linarith
    have he (t : ℝ) (h₁ : |t-x| < r) (h₂ : t ≠ x) :
        ∀ᶠ z in 𝓝 y, liftPoint t z ∉ V := by
      have hne : fiber F y t ≠ 0 := fun e => h₂ (hs.self_of_nhds x t hx e h₁)
      have hc : Continuous fun z : Vec n => (z,t) := continuous_id.prodMk continuous_const
      exact ((hv.open_outside.preimage hc).eventually_mem (hout t hne)).mono fun _ hz => hv.excluded hz
    have hu := he u (abs_lt.mpr (by constructor <;> linarith)) hux.ne
    have hv' := he v (abs_lt.mpr (by constructor <;> linarith)) hxv.ne'
    have hi : ∀ᶠ t in 𝓝 x, t ∈ Ioo u v := Ioo_mem_nhds hux hxv
    exact ((hs.and (hu.and hv')).prod_nhds hi).mono fun _ h =>
      hv.short h.1.1 hw h.1.2.1 h.1.2.2 h.2
  · exact (hv.open_outside.eventually_mem (hout x hx)).mono fun _ h => hv.excluded h

theorem Region.no_above (hv : Region F V) (hy : box y) (hn : y ∉ above V)
    (hr : 0 < r) (hs : ∀ᶠ z in 𝓝 y, Separated (fiber F z) r) :
    ∀ᶠ z in 𝓝 y, z ∉ above V := by
  have ht : ({y} : Set (Vec n)) ×ˢ Icc (0:ℝ) 1 ⊆ interior (liftPair ⁻¹' V)ᶜ := by
    rintro ⟨z,t⟩ ⟨rfl,_⟩
    exact hv.no_visit hy hn hr hs _
  obtain ⟨U,W,hU,_,hyU,hW,he⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior ht
  filter_upwards [hU.mem_nhds (hyU (mem_singleton y))] with z hz
  rintro ⟨t,ht⟩
  have hh : (z,t) ∈ U ×ˢ W := ⟨hz,hW (Ioo_subset_Icc_self (hv.inside ht).1)⟩
  exact interior_subset (he hh) ht

variable {a k : ℕ}
theorem Good.region (hf : Regular d F) (h : Good (d+2) a k F) (hv : Region F V) :
    Region (project (d+2) a k F) (domainOf (project (d+2) a k F) ∩ above V) := by
  have ho := open_domain (hf.projected h.le k).1
  refine ⟨ho.inter hv.open_above,inter_subset_left,isOpen_iff_mem_nhds.mpr ?_⟩
  intro z hz
  obtain ⟨r,hr,hs⟩ := h.local_gap hf z hz.1.2
  have hn : z ∉ above V := fun e => hz.2 ⟨hz.1,e⟩
  filter_upwards [ho.mem_nhds hz.1,hv.no_above hz.1.1 hn hr hs] with w hw he
  exact ⟨hw,fun u => he u.2⟩

theorem Good.hit (hf : Regular d F) (h : Good (d+2) a k F) (hv : Region F V)
    (hn : V.Nonempty) : (domainOf (project (d+2) a k F) ∩ above V).Nonempty := by
  obtain ⟨x,hx⟩ := hn
  have hx' : liftPoint (x 0) (Fin.tail x) ∈ V := by rw [liftPoint,Fin.cons_self_tail]; exact hx
  obtain ⟨y,⟨t,ht⟩,hy⟩ :=
    (hf.projected h.le k).dense h.some hv.open_above ⟨_,x 0,hx'⟩
  exact ⟨y,⟨(hv.inside ht).2,hy⟩,t,ht⟩

end Decision
end OpenLoop
end
