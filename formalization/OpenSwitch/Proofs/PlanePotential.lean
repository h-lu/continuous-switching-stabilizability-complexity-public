module

public import OpenSwitch.Proofs.PlaneVelocity
/-! A monotone logarithmic function excludes contraction when all pairs grow. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Plane

variable {L : Family m 2} {A B : Mat 2} {x y : Vec 2} {t s : ℝ}

def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, f u

def logRatio (x : Vec 2) := Real.log (x 1) - Real.log (x 0)

def potential (f : ℝ → ℝ) (x : Vec 2) := Real.log (x 0) + primitive f (logRatio x)

variable {f : ℝ → ℝ}

theorem prim_deriv (hf : Continuous f) (t : ℝ) : HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem potential_bound (hf : Continuous f) (h : ∀ t, f t ∈ Icc (0:ℝ) 1)
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1) : potential f x < 0 := by
  have hl (i) : Real.log (x i) < 0 := Real.log_neg (hx i) (hx' i)
  have hz : primitive f 0 = 0 := by simp [primitive]
  unfold potential
  rcases le_total (logRatio x) 0 with hq|hq
  · have hm : Monotone (primitive f) := monotone_of_hasDerivAt_nonneg (prim_deriv hf)
      (fun t => (h t).1)
    exact add_neg_of_neg_of_nonpos (hl 0) ((hm hq).trans_eq hz)
  · have hm : Monotone (fun t => t - primitive f t) := monotone_of_hasDerivAt_nonneg
      (fun t => (hasDerivAt_id' t).fun_sub (prim_deriv hf t)) (fun t => sub_nonneg.mpr (h t).2)
    have hb := hm hq
    simp only [hz,logRatio] at hb ⊢
    linarith [hl 1]

theorem potential_deriv (hf : Continuous f) (A : Mat 2) (x : Vec 2)
    (hx : ∀ i, 0 < (flow A t).mulVec x i) :
    let q := logRatio ((flow A t).mulVec x)
    HasDerivAt (fun r => potential f ((flow A r).mulVec x))
      (blend (speed A q) (speed' A q) (f q)) t := by
  dsimp only
  have h := hasDerivAt_pi.mp (state_deriv A x t)
  have h₀ := (h 0).log (hx 0).ne'
  have h₁ := (h 1).log (hx 1).ne'
  have he := h₀.fun_add ((prim_deriv hf _).comp t (h₁.fun_sub h₀))
  rw [(log_speed A hx).1,(log_speed A hx).2] at he
  convert he using 1
  · rfl
  unfold blend logRatio
  ring

theorem potential_flow (hf : Continuous f) (hm : Metzler A)
    (hp : ∀ q, 0 < blend (speed A q) (speed' A q) (f q)) (ht : 0 ≤ t)
    (hx : ∀ i, 0 < x i) : potential f x ≤ potential f ((flow A t).mulVec x) := by
  let F (r : ℝ) := potential f ((flow A r).mulVec x)
  let v (r : ℝ) := let q := logRatio ((flow A r).mulVec x)
                   blend (speed A q) (speed' A q) (f q)
  have hd (r) (hr : r ∈ Icc 0 t) : HasDerivAt F (v r) r :=
    potential_deriv hf A x ((hm.flow hr.1).vec_pos (flow_unit _ _) hx)
  have hm' : MonotoneOn F (Icc 0 t) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc _ _) (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt) (fun r _ => (hp _).le)
  simpa [F] using hm' (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

theorem potential_word (hf : Continuous f) (hm : ∀ i, Metzler (L i))
    (hp : ∀ q i, 0 < blend (speed (L i) q) (speed' (L i) q) (f q))
    {w : Word 2} (hw : Legal L .listed .free w) (hx : ∀ i, 0 < x i) :
    potential f x ≤ potential f ((endpoint w).mulVec x) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    obtain ⟨⟨ht,i,hi⟩,hw⟩ := legal_cons.mp hw
    rw [endpoint_cons,hi,← Matrix.mulVec_mulVec]
    exact (potential_flow hf (hm i) (fun q => hp q i) ht.1.le hx).trans
      (ih hw (((hm i).flow ht.1.le).vec_pos (flow_unit _ _) hx))

theorem metzler_unstable (hm : 0 < m) (hL : ∀ i, Metzler (L i)) (hp : PairsPositive L) :
    ¬ Stable L .listed .free := by
  intro hs
  obtain ⟨f,hf,h⟩ := velocity_select hL hp
  obtain ⟨w,hw,_,he⟩ := hs.small_word hm trivial (show (0:ℝ) < 1/2 by norm_num)
  let x : Vec 2 := fun _ => 1
  have hx (i) : 0 < x i := zero_lt_one
  have hlen : length₂ x ≤ 2 := by
    have hh := length_sq x
    simp [x] at hh
    nlinarith
  have hy := (hw.endpoint_nn hL).vec_pos (endpoint_unit w) hx
  have hy' (i) : (endpoint w).mulVec x i < 1 := by
    apply lt_of_le_of_lt ((le_abs_self _).trans ((abs_le_length _ i).trans
      (length_mulVec_le _ _)))
    linarith [mul_le_mul_of_nonneg_left hlen (norm_nonneg (endpoint w))]
  have he' := (potential_word hf hL (fun q => (h q).2) hw hx).trans_lt
    (potential_bound hf (fun q => (h q).1) hy hy')
  simp [x,potential,logRatio,primitive] at he'

end Plane
end OpenLoop
end
