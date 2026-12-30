module

public import OpenSwitch.Proofs.UniformGap

/-!
Control the projection of an open region and motion along vertical intervals avoiding the
boundary.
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


open Polynomial

theorem Regular.dense {Q : Vec n → ℝ} (h : Regular d Q) (hn : ∃ y, Q y ≠ 0)
    {U : Set (Vec n)} (ho : IsOpen U) (hu : U.Nonempty) : ∃ y ∈ U, Q y ≠ 0 := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hn
  let g := fun t : ℝ => x + t • (y-x)
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨p,_,he⟩ := h.2 x (y-x)
  have hp : p ≠ 0 := by
    intro hp
    have hh := he 1
    simp only [hp,eval_zero,one_smul,add_sub_cancel] at hh
    exact hy hh.symm
  have h0 : (0:ℝ) ∈ g ⁻¹' U := by simpa [g] using hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((ho.preimage hg).mem_nhds h0)
  obtain ⟨t,ht,hp'⟩ := (Ioo_infinite hr).exists_notMem_finite (finite_setOfPred_isRoot hp)
  exact ⟨g t,hs (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht.1] using ht.2),
    fun e => hp' ((he t).trans e)⟩

def liftPair (p : Vec n × ℝ) := liftPoint p.2 p.1
theorem continuous_pair : Continuous (liftPair (n:=n)) :=
  lift_continuous continuous_snd continuous_fst

def outside (F : Vec (n+1) → ℝ) (V : Set (Vec (n+1))) : Set (Vec n × ℝ) :=
  liftPair ⁻¹' (domainOf F \ V) ∪ Prod.snd ⁻¹' (Icc 0 1)ᶜ
def above (V : Set (Vec (n+1))) := {y : Vec n | ∃ t, liftPoint t y ∈ V}

variable {F : Vec (n+1) → ℝ} {V : Set (Vec (n+1))} {x : ℝ} {y : Vec n}

theorem Region.open_above (hv : Region F V) : IsOpen (above V) := by
  have he : above V = Prod.fst '' (liftPair ⁻¹' V) := by
    ext y
    exact ⟨fun ⟨t,ht⟩ => ⟨(y,t),ht,rfl⟩,by rintro ⟨⟨z,t⟩,ht,rfl⟩; exact ⟨t,ht⟩⟩
  rw [he]
  exact isOpenMap_fst _ (hv.1.preimage continuous_pair)

theorem Region.open_outside (hv : Region F V) : IsOpen (outside F V) :=
  (hv.2.2.preimage continuous_pair).union (isClosed_Icc.isOpen_compl.preimage continuous_snd)

theorem Region.inside (hv : Region F V) (hx : liftPoint x y ∈ V) :
    x ∈ Ioo 0 1 ∧ box y := box_lift.mp (hv.2.1 hx).1

theorem Region.excluded (hv : Region F V) (hx : (y,x) ∈ outside F V) :
    liftPoint x y ∉ V := by
  rcases hx with hx|hx
  · exact hx.2
  · exact fun h => hx (Ioo_subset_Icc_self (hv.inside h).1)

theorem outside_mem (hy : box y) (hx : fiber F y x ≠ 0) (hv : liftPoint x y ∉ V) :
    (y,x) ∈ outside F V := by
  by_cases he : x ∈ Icc (0:ℝ) 1
  · have h0 : x ≠ 0 := fun e => hx (by rw [e,fiber_zero])
    have h1 : x ≠ 1 := fun e => hx (by rw [e,fiber_one])
    have hg : F (liftPoint x y) ≠ 0 := fun e => hx (by rw [fiber,e,mul_zero])
    exact .inl ⟨⟨box_lift.mpr ⟨⟨he.1.lt_of_ne h0.symm,he.2.lt_of_ne h1⟩,hy⟩,hg⟩,hv⟩
  · exact .inr he

theorem Region.slide (hv : Region F V) {I : Set ℝ} (hi : IsPreconnected I)
    (hx : x ∈ I) (hx' : liftPoint x y ∈ V)
    (hn : ∀ t ∈ I, fiber F y t ≠ 0) : ∀ t ∈ I, liftPoint t y ∈ V := by
  let g := fun t : ℝ => (y,t)
  have hc : Continuous g := continuous_const.prodMk continuous_id
  refine IsPreconnected.subset_left_of_subset_union
    ((hv.1.preimage continuous_pair).preimage hc) (hv.open_outside.preimage hc) ?_ ?_
    ⟨x,hx,hx'⟩ hi
  · exact disjoint_left.mpr fun _ ha hb => hv.excluded hb ha
  · intro t ht
    by_cases e : liftPoint t y ∈ V
    · exact .inl e
    · exact .inr (outside_mem (hv.inside hx').2 (hn t ht) e)

end Decision
end OpenLoop
end
