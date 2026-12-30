module

public import OpenSwitch.Proofs.Estimates

/-!
# Calculus for components of a trajectory
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

structure ACLine (s t : ℝ) (f v : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval f s t
  deriv : ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt f (v r) r

namespace ACLine

variable {s t a b : ℝ} {f v g w : ℝ → ℝ}

theorem cont (h : ACLine s t f v) (hst : s ≤ t) : ContinuousOn f (Icc s t) := by
  simpa [uIcc_of_le hst] using h.ac.continuousOn

theorem cong (h : ACLine s t f v) (he : ∀ r ∈ Icc s t, v r = w r) : ACLine s t f w := by
  refine ⟨h.ac,?_⟩
  filter_upwards [h.deriv,ae_restrict_mem measurableSet_Icc] with r hr hx
  rwa [he r hx] at hr

theorem restrict (h : ACLine s t f v) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    ACLine a b f v := by
  have h' : Icc a b ⊆ Icc s t := Icc_subset_Icc ha hb
  exact ⟨h.ac.mono (by rw [uIcc_of_le hab,uIcc_of_le (ha.trans (hab.trans hb))]; exact h'),
    ae_restrict_of_ae_restrict_of_subset h' h.deriv⟩

theorem const (c : ℝ) : ACLine s t (fun _ => c) (fun _ => 0) :=
  ⟨(show ContDiff ℝ 1 (fun _ : ℝ => c) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval,
    .of_forall fun _ => hasDerivAt_const _ _⟩

theorem add (h : ACLine s t f v) (h' : ACLine s t g w) :
    ACLine s t (fun r => f r + g r) (fun r => v r + w r) :=
  ⟨h.ac.fun_add h'.ac,(h.deriv.and h'.deriv).mono fun _ hm => hm.1.fun_add hm.2⟩

theorem sub (h : ACLine s t f v) (h' : ACLine s t g w) :
    ACLine s t (fun r => f r - g r) (fun r => v r - w r) :=
  ⟨h.ac.fun_sub h'.ac,(h.deriv.and h'.deriv).mono fun _ hm => hm.1.fun_sub hm.2⟩

theorem scale (c : ℝ) (h : ACLine s t f v) :
    ACLine s t (fun r => c * f r) (fun r => c * v r) :=
  ⟨h.ac.const_mul c,h.deriv.mono fun _ hm => hm.const_mul c⟩

theorem mul (h : ACLine s t f v) (h' : ACLine s t g w) :
    ACLine s t (fun r => f r * g r) (fun r => v r * g r + f r * w r) :=
  ⟨h.ac.fun_mul h'.ac,(h.deriv.and h'.deriv).mono fun _ hm => hm.1.fun_mul hm.2⟩

theorem sq (h : ACLine s t f v) :
    ACLine s t (fun r => (f r)^2) (fun r => 2*f r*v r) := by
  simp only [pow_two]
  exact (h.mul h).cong (fun _ _ => by ring)

theorem sum {ι : Type} [Fintype ι] {f v : ℝ → ι → ℝ}
    (h : ∀ i, ACLine s t (fun r => f r i) (fun r => v r i)) :
    ACLine s t (fun r => ∑ i, f r i) (fun r => ∑ i, v r i) := by
  suffices ∀ S : Finset ι, ACLine s t (fun r => ∑ i ∈ S, f r i)
      (fun r => ∑ i ∈ S, v r i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (const (s := s) (t := t) 0)
  | @insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem upper (h : ACLine s t f v) (hst : s ≤ t) (a : ℝ)
    (hv : ∀ r ∈ Icc s t, v r ≤ a*f r) : f t ≤ Real.exp (a*(t-s)) * f s := by
  refine weighted_upper hst h.ac ?_
  filter_upwards [h.deriv,ae_restrict_mem measurableSet_Icc] with r hr hx
  exact ⟨_,hr,hv r hx⟩

theorem lower (h : ACLine s t f v) (hst : s ≤ t) (a : ℝ)
    (hv : ∀ r ∈ Icc s t, a*f r ≤ v r) : Real.exp (a*(t-s)) * f s ≤ f t := by
  have hh := (h.scale (-1)).upper hst a (fun r hr => by linarith [hv r hr])
  linarith

theorem exact_growth (h : ACLine s t f v) (hst : s ≤ t) (a : ℝ)
    (hv : ∀ r ∈ Icc s t, v r = a*f r) : f t = Real.exp (a*(t-s)) * f s :=
  le_antisymm (h.upper hst a fun r hr => (hv r hr).le)
    (h.lower hst a fun r hr => (hv r hr).ge)

theorem project {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℝ → E} (hx : AbsolutelyContinuousOnInterval x s t)
    (hy : ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt x (y r) r)
    (F : E →L[ℝ] ℝ) : ACLine s t (fun r => F (x r)) (fun r => F (y r)) :=
  ⟨F.lipschitzWith.comp_absolutelyContinuousOnInterval hx,
    hy.mono fun _ h => F.hasFDerivAt.comp_hasDerivAt _ h⟩

theorem mulVec {x y : ℝ → Vec n}
    (hx : ∀ i, ACLine s t (fun r => x r i) (fun r => y r i)) (M : Mat n) (i : Fin n) :
    ACLine s t (fun r => M.mulVec (x r) i) (fun r => M.mulVec (y r) i) := by
  unfold Matrix.mulVec dotProduct
  exact sum (f := fun r j => M i j * x r j) (v := fun r j => M i j * y r j)
    (fun j => (hx j).scale (M i j))

end ACLine

theorem StateOn.coord {x : ℝ → Vec d} {A : Signal d} {s t : ℝ} (h : StateOn A x s t)
    (i : Fin d) : ACLine s t (fun r => x r i) (fun r => (A r).mulVec (x r) i) :=
  ACLine.project (y := fun r => (A r).mulVec (x r)) h.1 h.2
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)

theorem StateOn.map {x : ℝ → Vec d} {A : Signal d} {B : Signal n} {s t : ℝ}
    (h : StateOn A x s t) (f : Vec d →L[ℝ] Vec n)
    (hcomm : ∀ r ∈ Icc s t, f ((A r).mulVec (x r)) = (B r).mulVec (f (x r))) :
    StateOn B (fun r => f (x r)) s t := by
  refine ⟨f.lipschitzWith.comp_absolutelyContinuousOnInterval h.1,?_⟩
  filter_upwards [h.2,ae_restrict_mem measurableSet_Icc] with r hr hx
  rw [← hcomm r hx]
  exact f.hasFDerivAt.comp_hasDerivAt _ hr

end OpenLoop
end
