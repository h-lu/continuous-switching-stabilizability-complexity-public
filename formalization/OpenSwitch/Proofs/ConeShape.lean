module

public import OpenSwitch.Proofs.Predecessor

/-!
Prove closedness and pointedness of the polygon cone using its common time coordinate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace PolyCircuit
variable {D E : ℚ} {M N : RatMat 2} {X Y : Vec 3}

variable {h : ℕ} {P : Preset m n h} {A : Table m 2} {i j k : Fin n} {s : Fin h}

variable {U : Fin n → Embed} {u v : Vec 5}

theorem cone_zero (U : Fin n → Embed) : 0 ∈ polygonCone U :=
  ⟨fun _ => 0,fun _ => lor_zero,by simp⟩

theorem cone_plus (hu : u ∈ polygonCone U) (hv : v ∈ polygonCone U) :
    u+v ∈ polygonCone U := by
  obtain ⟨X,hx,rfl⟩ := hu
  obtain ⟨Y,hy,rfl⟩ := hv
  exact ⟨fun i => X i+Y i,fun i => lor_add (hx i) (hy i),by
    simp only [Matrix.mulVec_add,Finset.sum_add_distrib]⟩

theorem cone_scale (hu : u ∈ polygonCone U) {a : ℝ} (ha : 0 ≤ a) :
    a • u ∈ polygonCone U := by
  obtain ⟨X,hx,rfl⟩ := hu
  exact ⟨fun i => a • X i,fun i => lor_smul ha (hx i),by
    simp only [Matrix.mulVec_smul,Finset.smul_sum]⟩

theorem cone_convex (U : Fin n → Embed) : Convex ℝ (polygonCone U) :=
  fun _ hu _ hv _ _ ha hb _ => cone_plus (cone_scale hu ha) (cone_scale hv hb)

theorem cone_one (U : Fin n → Embed) (i : Fin n) (hx : Lorentz X) :
    (rectReal (U i)).mulVec X ∈ polygonCone U := by
  refine ⟨fun j => if j=i then X else 0,fun j => by dsimp; split <;> simp [hx],?_⟩
  rw [Finset.sum_eq_single i]
  · simp [rectReal]
  · intro j _ h; simp [h]
  · simp

def TimeRead (U : Fin n → Embed) : Prop :=
  ∀ (i : Fin n) (X : Vec 3), (rectReal (U i)).mulVec X 0 = X 0

theorem time_store (P : Preset m n h) (ε : ℚ) : TimeRead (circuit P ε).U := by
  intro i X
  simp [rectReal,circuit,store,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

def aggregate (U : Fin n → Embed) (X : Fin n → Vec 3) :=
  ∑ i, (rectReal (U i)).mulVec (X i)

theorem aggregate_bound (ht : TimeRead U) {X : Fin n → Vec 3} (hx : ∀ i, Lorentz (X i))
    (i : Fin n) : X i 0 ≤ aggregate U X 0 := by
  rw [aggregate,Finset.sum_apply]
  simp only [ht _ _]
  exact Finset.single_le_sum (f := fun i => X i 0) (fun i _ => lor_time (hx i)) (Finset.mem_univ i)

theorem time_nonneg (ht : TimeRead U) (hu : u ∈ polygonCone U) : 0 ≤ u 0 := by
  obtain ⟨X,hx,rfl⟩ := hu
  change 0 ≤ aggregate U X 0
  rw [aggregate,Finset.sum_apply]
  exact Finset.sum_nonneg fun i _ => by rw [ht]; exact lor_time (hx _)

theorem cone_pointed (ht : TimeRead U) (hu : u ∈ polygonCone U) (hv : -u ∈ polygonCone U) :
    u = 0 := by
  have hh := time_nonneg ht hv
  obtain ⟨X,hx,rfl⟩ := hu
  have hz : aggregate U X 0 ≤ 0 := neg_nonneg.mp hh
  have he (i) : X i = 0 := by
    by_contra hn
    exact (lor_ne (hx i) hn).not_ge ((aggregate_bound ht hx i).trans hz)
  simp [he]

theorem cone_closed (ht : TimeRead U) : IsClosed (polygonCone U) := by
  apply isClosed_of_closure_subset
  intro u hu
  let T := u 0 + 1
  let S := {X : Vec 3 | Lorentz X ∧ X 0 ≤ T}
  have hs : IsCompact S := by
    have hb : IsCompact (Icc (fun _ : Fin 3 => -T) (fun _ => T)) := isCompact_Icc
    refine hb.of_isClosed_subset (lor_closed.inter (isClosed_le (continuous_apply _) continuous_const)) ?_
    rintro X ⟨hx,hq⟩
    exact ⟨fun i => (abs_le.mp ((lor_bound hx i).trans hq)).1,
      fun i => (abs_le.mp ((lor_bound hx i).trans hq)).2⟩
  have hc : Continuous (aggregate U) := by unfold aggregate; fun_prop
  have hi := ((isCompact_pi_infinite (s := fun _ : Fin n => S) (fun _ => hs)).image hc).isClosed
  have : (𝓝[polygonCone U] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hu
  have ha : ∀ᶠ v in 𝓝[polygonCone U] u, v 0 < T :=
    ((continuous_apply 0).continuousWithinAt).eventually (gt_mem_nhds (by unfold T; linarith))
  suffices u ∈ aggregate U '' {X | ∀ i, X i ∈ S} by
    obtain ⟨X,hx,rfl⟩ := this
    exact ⟨X,fun i => (hx i).1,rfl⟩
  apply hi.mem_of_tendsto (show Tendsto id (𝓝[polygonCone U] u) (𝓝 u) from nhdsWithin_le_nhds)
  filter_upwards [ha,self_mem_nhdsWithin] with v hv h
  obtain ⟨X,hx,rfl⟩ := h
  exact ⟨X,fun i => ⟨hx i,(aggregate_bound ht hx i).trans hv.le⟩,rfl⟩

theorem rect_product (B : Retraction) (F : Embed) :
    rectReal B * rectReal F = realMat (B*F) := by
  ext i j; simp [rectReal,realMat,Matrix.mul_apply]

theorem cone_into {B : Retraction}
    (h : ∀ i, ∀ X, Lorentz X → Lorentz ((realMat (B*U i)).mulVec X)) (hu : u ∈ polygonCone U) :
    Lorentz ((rectReal B).mulVec u) := by
  obtain ⟨X,hx,rfl⟩ := hu
  change Lorentz ((rectReal B).mulVec (aggregate U X))
  rw [aggregate,Matrix.mulVec_sum]
  exact lor_sum fun i _ => by rw [Matrix.mulVec_mulVec,rect_product]; exact h _ _ (hx _)

end PolyCircuit
end OpenLoop
end
