module

public import OpenSwitch.Proofs.BlendHolds

/-!
Obtain opposite signs at two legal root durations and interpolate in time or in convex weights.

Use the same tail word for the two endpoint signs. With a continuous clock, vary only the root
duration between the two legal values. For a grid the convexified control permits variation of
the generators with all durations fixed. The listed grid is excluded by the definition of
GapClass.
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

open Hold

/-- A projection product separates two starts with an arbitrarily large ratio. -/
def RatioWords (P : Table m d) (a z f : QVec d) :=
  ∀ r : ℝ, 0 < r → ∃ w : List (Fin m),
    evalQ P z f w < 0 ∧ r*(-(evalQ P z f w:ℝ)) < (evalQ P a f w:ℝ)

variable {P : Table m d} {a z f : QVec d} {i : Fin m} {c : Timing}

def withRoot (P : Table m d) (a f : QVec d) (i : Fin m) (t : ℝ) (X : Mat d) :=
  gain (asReal f) (X * flow (damp (realize P) i) t) (asReal a)

theorem root_limit (hp : ∀ j, P j * P j = P j) (hr : (P i).mulVec a = z) (l : List (Fin m)) :
    Tendsto (fun t => withRoot P a f i t (realMat (discrete P l))) atTop (𝓝 (evalQ P z f l:ℝ)) := by
  have ht := ((continuous_gain (asReal f) (asReal a)).tendsto _).comp
    ((idem_tendsto (real_idem (hp i))).const_mul (realMat (discrete P l)))
  rw [cast_eval]
  simpa only [Function.comp_def,withRoot,damp,realize,gain_dot,← Matrix.mulVec_mulVec,
    real_mulVec,hr] using ht

theorem root_first (hp : ∀ j, P j * P j = P j) (hr : (P i).mulVec a = z)
    (hw : RatioWords P a z f) {t : ℝ} (ht : 0 < t) :
    ∃ l, evalQ P z f l < 0 ∧ 0 < withRoot P a f i t (realMat (discrete P l)) := by
  obtain ⟨l,hz,hh⟩ := hw (Real.exp t) (Real.exp_pos t)
  refine ⟨l,hz,?_⟩
  let X := realMat (discrete P l)
  have he : gain (asReal f) (X * realMat (P i)) (asReal a) = (evalQ P z f l:ℝ) := by
    rw [cast_eval,gain_dot,gain_dot,← Matrix.mulVec_mulVec,real_mulVec,hr]
  rw [withRoot,damp,realize,flow_idem (real_idem (hp i)) ht.le,mul_add,Matrix.mul_smul,
    Matrix.mul_smul,mul_one,gain_affine,he,← cast_eval,Real.exp_neg]
  have h₁ := (lt_inv_mul_iff₀ (Real.exp_pos t)).mpr hh
  have h₂ : (evalQ P z f l:ℝ) < 0 := by exact_mod_cast hz
  linarith only [h₁,mul_neg_of_pos_of_neg (inv_pos.mpr (Real.exp_pos t)) h₂]

theorem root_signs (hp : ∀ j, P j * P j = P j) (hr : (P i).mulVec a = z)
    (hw : RatioWords P a z f) (hc : ValidClock c) :
    ∃ t s w, Duration c t ∧ Duration c s ∧ t ≤ s ∧ Legal (damp (realize P)) .listed c w ∧
      0 < withRoot P a f i t (endpoint w) ∧ withRoot P a f i s (endpoint w) < 0 := by
  obtain ⟨t,_,ht⟩ := Duration.exists_gt hc 0
  obtain ⟨l,hz,hh⟩ := root_first hp hr hw ht.1
  have hz' : (evalQ P z f l:ℝ) < 0 := by exact_mod_cast hz
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((root_limit hp hr l).eventually (gt_mem_nhds hz'))
  obtain ⟨s,hst,hs⟩ := Duration.exists_gt hc (max T t)
  have hk := hT s ((le_max_left _ _).trans hst.le)
  have hu (r : ℝ) := ((continuous_gain (asReal f) (asReal a)).tendsto _).comp
    ((repeated_limit hp l).mul_const (flow (damp (realize P) i) r))
  obtain ⟨R,hR⟩ := eventually_atTop.mp (((hu t).eventually (lt_mem_nhds hh)).and
    ((hu s).eventually (gt_mem_nhds hk)))
  obtain ⟨r,hr',hd⟩ := Duration.exists_gt hc R
  exact ⟨t,s,_,ht,hs,(le_max_right _ _).trans hst.le,repeat_legal _ _ hd,hR r hr'.le⟩

theorem root_zero {Q : Table m 5} {v y g : QVec 5} (hp : ∀ j, Q j * Q j = Q j)
    (hr : (Q i).mulVec v = y) (hw : RatioWords Q v y g) (hg : pairQ g v = 1)
    (u) (hc : GapClass u c) : FiniteZero Q v g u c := by
  obtain ⟨t,s,w,ht,hs,hst,hl,hy,hn⟩ := root_signs hp hr hw hc.1
  let L := damp (realize Q)
  let B := back 4 (asReal v) (asReal g)
  have he (r : ℝ) (hd : Duration c r) : Legal (appendMode L B) .listed c ((r,L i)::w) :=
    (legal_cons.mpr ⟨⟨hd,allowed_index L .listed i⟩,hl⟩).append_mode _
  rw [FiniteZero,gap_real]
  by_cases hcc : ContinuousClock c
  · have hu := (continuous_gain (asReal g) (asReal v)).comp
      (continuous_const (y := endpoint w) |>.mul (flow_contDiff (L i)).continuous)
    obtain ⟨r,hr',he'⟩ := intermediate_value_Icc' hst hu.continuousOn
      (show (0:ℝ) ∈ Icc (withRoot Q v g i s (endpoint w)) (withRoot Q v g i t (endpoint w)) from
        ⟨hn.le,hy.le⟩)
    have hleg := (he r (duration_mono hcc ht hr'.1)).of_listed u
    exact ⟨_,hleg,hleg.pos (by simp),by rw [endpoint_cons]; exact he'⟩
  · have hh : u = .hull := by cases c <;> first | exact hc.2 | exact (hcc trivial).elim
    subst u
    exact blend_zero_gain (pair_one hg) (he s hs).hull (Allowed.last L B _)
      ((he s hs).pos (by simp)) (by rw [endpoint_cons]; exact hn)

end PolyCircuit
end OpenLoop
end
