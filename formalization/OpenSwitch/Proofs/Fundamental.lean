module

public import OpenSwitch.Proofs.Volterra

/-!
# Fundamental matrices and concatenation

The Volterra solution acts on every initial value. The frozen definition
then determines all transition matrices at nonnegative starting times.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {A : Signal d} {F H : ℝ → Signal d} {L : Family m d}
  {u : Control} {c : Timing} {K s t r : ℝ}

def act (x : Vec d) : Mat d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.mulVec x
      map_add' := fun M N => Matrix.add_mulVec M N x
      map_smul' := fun a M => Matrix.smul_mulVec a M x }

theorem MatrixOn.state {X : Signal d} (h : MatrixOn A X s t) (x : Vec d) :
    StateOn A (fun z => (X z).mulVec x) s t := by
  refine ⟨(act x).lipschitzWith.comp_absolutelyContinuousOnInterval h.1, ?_⟩
  filter_upwards [h.2] with z hz
  rw [Matrix.mulVec_mulVec]
  exact (act x).hasFDerivAt.comp_hasDerivAt z hz

theorem Fundamental.eq (hf : Fundamental A F) (hh : Fundamental A H)
    (hs : 0 ≤ s) (hst : s ≤ t) : F s t = H s t := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,hx,rfl⟩ := (hf s hs).1 v
  exact ((hf s hs).2.2 t hst x hx).symm.trans ((hh s hs).2.2 t hst x hx)

theorem Fundamental.self (hf : Fundamental A F) (hs : 0 ≤ s) : F s s = 1 := (hf s hs).2.1

theorem Fundamental.comp (hf : Fundamental A F) (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) :
    F s t = F r t * F s r := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,hx,rfl⟩ := (hf s hs).1 v
  rw [← Matrix.mulVec_mulVec, ← (hf s hs).2.2 r hsr x hx,
    ← (hf s hs).2.2 t (hsr.trans hrt) x hx]
  exact (hf r (hs.trans hsr)).2.2 t hrt x (hx.restrict hsr)

theorem Fundamental.local_eq (hf : Fundamental A F) (ha : Coeff A K)
    {X : Signal d} (hs : 0 ≤ s) (hst : s ≤ t) (h : MatrixOn A X s t) (h₀ : X s = 1) :
    F s t = X t := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,hx,rfl⟩ := (hf s hs).1 v
  rw [← (hf s hs).2.2 t hst x hx]
  exact StateOn.unique (hx t hst) (h.state (x s)) ha hs hst
    (by rw [h₀, Matrix.one_mulVec])

theorem Simplex.unit (i : Fin m) : Simplex (OpenLoop.unit i) := by
  constructor
  · intro j
    unfold OpenLoop.unit
    split <;> simp
  · simp [OpenLoop.unit]

@[simp] theorem mix_unit (L : Family m d) (i : Fin m) : mix L (unit i) = L i := by
  simp [mix, unit, ite_smul]

theorem allowed_index (L : Family m d) (u : Control) (i : Fin m) : Allowed L u (L i) := by
  cases u with
  | listed => exact ⟨i, rfl⟩
  | hull => exact ⟨unit i, Simplex.unit i, (mix_unit _ _).symm⟩

theorem Allowed.hull {B : Mat d} (hb : Allowed L u B) : InHull L B := by
  cases u with
  | listed =>
    obtain ⟨i,rfl⟩ := hb
    exact allowed_index L .hull i
  | hull => exact hb

theorem Allowed.const {B : Mat d} (hb : Allowed L u B) (c : Timing) :
    Admissible L u c (fun _ => B) := by
  refine ⟨aemeasurable_const, fun _ _ => hb, Or.inr (Or.inl
    ⟨[], ?_, ?_, B, hb, fun _ _ => rfl⟩)⟩
  · simp [Legal]
  · intro i
    exact Fin.elim0 i

variable [NeZero d]

theorem Coeff.evolution_solves (ha : Coeff A K) (hs : 0 ≤ s) (v : Vec d) :
    Solves A s (fun r => (evolution A s r).mulVec v) :=
  fun _ hst => (ha.evolution_on hs hst).state v

theorem Coeff.fundamental (ha : Coeff A K) : Fundamental A (evolution A) := by
  intro s hs
  refine ⟨fun v => ⟨_, ha.evolution_solves hs v, by
    rw [ha.evolution_self hs, Matrix.one_mulVec]⟩, ha.evolution_self hs, ?_⟩
  intro t hst x hx
  exact StateOn.unique (hx t hst) ((ha.evolution_on hs hst).state (x s)) ha hs hst
    (by rw [ha.evolution_self hs, Matrix.one_mulVec])

theorem Admissible.fundamental (h : Admissible L u c A) : Fundamental A (evolution A) := by
  obtain ⟨K,ha⟩ := h.hasBound
  exact ha.fundamental

theorem Fundamental.integral (hf : Fundamental A F) (ha : Coeff A K)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    F s t = 1 + ∫ r in s..t, A r * F s r := by
  rw [hf.eq ha.fundamental hs hst, ha.evolution_integral hs hst]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hst]
  intro x hx
  exact congrArg (A x * ·) (hf.eq ha.fundamental hs hx.1).symm

theorem Fundamental.bounds (hf : Fundamental A F) (ha : Coeff A K)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (-K*(t-s)) ≤ ‖F s t‖ ∧ ‖F s t‖ ≤ Real.exp (K*(t-s)) := by
  rw [hf.eq ha.fundamental hs hst]
  have he := ha.evolution_on hs hst
  have hb : ∀ᵐ r ∂volume.restrict (Icc s t), ∃ v,
      HasDerivAt (evolution A s) v r ∧ ‖v‖ ≤ K * ‖evolution A s r‖ := by
    filter_upwards [he.2, ae_restrict_mem measurableSet_Icc] with r hr hm
    exact ⟨_, hr, (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (ha.bound r (hs.trans hm.1)) (norm_nonneg _))⟩
  simpa only [ha.evolution_self hs, norm_one, mul_one] using ac_norm_bounds hst he.1 hb

theorem Fundamental.norm_pos (hf : Fundamental A F) (ha : Coeff A K)
    (hs : 0 ≤ s) (hst : s ≤ t) : 0 < ‖F s t‖ :=
  (Real.exp_pos _).trans_le (hf.bounds ha hs hst).1

theorem rates_nonempty (hm : 0 < m) (L : Family m d) (u : Control) (c : Timing) :
    (rates L u c).Nonempty := by
  have ha := (allowed_index L u ⟨0,hm⟩).const c
  exact ⟨_,_,_,ha,ha.fundamental,rfl⟩

end OpenLoop
end
