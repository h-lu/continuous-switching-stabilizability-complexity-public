module

public import OpenSwitch.Proofs.GraphUpper
public import Mathlib.Analysis.Calculus.Taylor

/-! Taylor estimates for time-symmetric words. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem flow_smooth (B : Mat d) {k : WithTop ℕ∞} : ContDiff ℝ k (flow B) := by
  have he : ContDiff ℝ k (NormedSpace.exp : Mat d → Mat d) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact he.comp (contDiff_id.smul contDiff_const)

namespace Dwell

variable {L : Family m d} {w : List (Fin m)} {t : ℝ}

def cycle (L : Family m d) (w : List (Fin m)) (t : ℝ) : Word d :=
  equalHolds L w t ++ equalHolds L w.reverse t

def X (L : Family m d) (w : List (Fin m)) (t : ℝ) := endpoint (cycle L w t)

theorem cycle_length (L : Family m d) (w : List (Fin m)) (t : ℝ) :
    (cycle L w t).length = 2*w.length := by simp [cycle,equalHolds,two_mul]

theorem cycle_legal (L : Family m d) (w : List (Fin m)) {c : Timing} (ht : Duration c t) :
    Legal L .listed c (cycle L w t) :=
  legal_append.mpr ⟨equalHolds_legal _ _ ht,equalHolds_legal _ _ ht⟩

theorem cycle_elapsed (L : Family m d) (w : List (Fin m)) (t : ℝ) :
    elapsed (cycle L w t) = 2*w.length*t := by
  rw [cycle,elapsed_append,equalHolds_elapsed,equalHolds_elapsed,List.length_reverse]; ring

@[simp] theorem X_nil (L : Family m d) (t : ℝ) : X L [] t = 1 := by simp [X,cycle,equalHolds]

theorem X_cons (L : Family m d) (i : Fin m) (w : List (Fin m)) (t : ℝ) :
    X L (i::w) t = flow (L i) t * X L w t * flow (L i) t := by
  have he : cycle L (i::w) t = (t,L i) :: (cycle L w t ++ [(t,L i)]) := by
    simp [cycle,equalHolds]
  rw [X,he,endpoint_cons,endpoint_append,endpoint_cons,endpoint_nil,one_mul]
  rfl

@[simp] theorem X_zero (L : Family m d) (w : List (Fin m)) : X L w 0 = 1 := by
  induction w with
  | nil => simp
  | cons i w ih => simp [X_cons,flow_zero,ih]

theorem X_inverse (L : Family m d) (w : List (Fin m)) (t : ℝ) :
    X L w (-t) * X L w t = 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have h : flow (L i) (-t) * flow (L i) t = 1 := by rw [← flow_add,neg_add_cancel,flow_zero]
    rw [X_cons,X_cons,← mul_assoc,← mul_assoc,mul_assoc _ (flow _ (-t)) (flow _ t),h,mul_one,
      mul_assoc _ (X L w (-t)) (X L w t),ih,mul_one,h]

theorem X_smooth (L : Family m d) (w : List (Fin m)) {k : WithTop ℕ∞} : ContDiff ℝ k (X L w) := by
  induction w with
  | nil => simpa only [show X L [] = fun _ => 1 from funext (X_nil L)] using
      (contDiff_const (c := (1:Mat d)) : ContDiff ℝ k (fun _ : ℝ => (1:Mat d)))
  | cons i w ih =>
    rw [show X L (i::w) = fun t => flow (L i) t * X L w t * flow (L i) t from funext (X_cons L i w)]
    exact ((flow_smooth _).mul ih).mul (flow_smooth _)

theorem X_at_zero (L : Family m d) (w : List (Fin m)) :
    HasDerivAt (X L w) (2 • firstOrder (equalHolds L w 1)) 0 := by
  induction w with
  | nil => simp [show X L [] = fun _ => 1 from funext (X_nil L),equalHolds,hasDerivAt_const]
  | cons i w ih =>
    have hh := ((flow_deriv (L i) 0).fun_mul ih).fun_mul (flow_deriv (L i) 0)
    simp only [X_zero,flow_zero,one_mul,mul_one] at hh
    rw [show X L (i::w) = fun t => flow (L i) t * X L w t * flow (L i) t from funext (X_cons L i w)]
    change HasDerivAt _ (2 • firstOrder ((1,L i) :: equalHolds L w 1)) 0
    rw [firstOrder_cons]
    simp only [one_smul,two_smul] at hh ⊢
    convert hh using 1
    abel


theorem symmetric_second {F : ℝ → Mat d} (hf : ContDiff ℝ 3 F) (h0 : F 0 = 1)
    (hinv : ∀ t, F (-t)*F t = 1) : deriv (deriv F) 0 = deriv F 0 * deriv F 0 := by
  have h (r : ℝ) := (hf.differentiable (by norm_num) r).hasDerivAt
  have hn (r : ℝ) : HasDerivAt (fun t => F (-t)) (-deriv F (-r)) r := by
    simpa [Function.comp_def] using (h (-r)).scomp r (hasDerivAt_id' r).fun_neg
  have h₁ (r : ℝ) : -deriv F (-r) * F r + F (-r) * deriv F r = 0 := by
    have hd := (hn r).fun_mul (h r)
    simp only [hinv] at hd
    exact hd.unique (hasDerivAt_const _ _)
  have h₂ : HasDerivAt (deriv F) (deriv (deriv F) 0) 0 :=
    ((ContDiff.deriv' (n := 2) hf).differentiable (by norm_num) 0).hasDerivAt
  have h₃ : HasDerivAt (fun t => -deriv F (-t)) (deriv (deriv F) 0) 0 := by
    have h₂' : HasDerivAt (deriv F) (deriv (deriv F) 0) (-0) := by rw [neg_zero]; exact h₂
    simpa [Function.comp_def] using (h₂'.scomp (0:ℝ) (show HasDerivAt (fun t : ℝ => -t) (-1) 0 from
      (hasDerivAt_id' _).fun_neg)).fun_neg
  have he := (h₃.fun_mul (h 0)).fun_add ((hn 0).fun_mul h₂)
  simp only [h₁] at he
  simp only [neg_zero,h0,one_mul,mul_one,neg_mul] at he
  have hz := he.unique (hasDerivAt_const _ _)
  ext i j
  have hh := congrArg (fun X : Mat d => X i j) hz
  simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.zero_apply] at hh
  linarith only [hh]

theorem symmetric_cubic {F : ℝ → Mat d} (hf : ContDiff ℝ 3 F) (h0 : F 0 = 1)
    (hinv : ∀ t, F (-t)*F t = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1,
      ‖F t - (1 + t • deriv F 0 + (t^2/2) • (deriv F 0 * deriv F 0))‖ ≤ C*t^3 := by
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound
    (n := 2) (a := 0) (b := 1) hf.contDiffOn
  refine ⟨|C|+1,by positivity,fun t ht => ?_⟩
  have he := hC t ht
  have hs := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)
  have hx : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ := iteratedDerivWithin_eq_iteratedDeriv (n := 1) hs
    (hf.contDiffAt.of_le (by norm_num) : ContDiffAt ℝ (↑(1:ℕ)) F 0) hx
  have h₂ := iteratedDerivWithin_eq_iteratedDeriv (n := 2) hs
    (hf.contDiffAt.of_le (by norm_num) : ContDiffAt ℝ (↑(2:ℕ)) F 0) hx
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,h0,h₂,h₁,
    iteratedDeriv_succ (n := 1),iteratedDeriv_one,symmetric_second hf h0 hinv] at he
  norm_num at he
  rw [show 1/(2:ℝ) * t^2 = t^2/2 by ring] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (pow_nonneg ht.1 _))


theorem X_upper [NeZero d] (L : Family m d) (hw : w.Nodup) (hl : 0 < w.length)
    {v : Vec d} (hv : ∀ i, 0 < v i) (he : (mix L (massOn w.toFinset)).mulVec v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ i,
      (X L w t).mulVec v i ≤ Real.exp (C*t^3) * v i := by
  let B := deriv (X L w) 0
  have hB : B.mulVec v = 0 := by
    rw [show B = _ from (X_at_zero L w).deriv,equalHolds_firstOrder L hw hl,two_smul,
      Matrix.add_mulVec,Matrix.smul_mulVec,he,smul_zero,add_zero]
  obtain ⟨k,hk,h⟩ := symmetric_cubic (X_smooth L w) (X_zero L w) (X_inverse L w)
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image v Finset.univ_nonempty
  let C := k * (length₂ v + 1) / v j
  have hc : 0 < C := div_pos
    (mul_pos hk (add_pos_of_nonneg_of_pos (length_nonneg _) one_pos)) (hv j)
  refine ⟨C,hc,fun t ht i => ?_⟩
  let R := X L w t - (1 + t • B + (t^2/2) • (B*B))
  have hR : R.mulVec v = (X L w t).mulVec v - v := by
    simp only [R,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec,hB,Matrix.mulVec_zero,smul_zero,add_zero]
  have hx := ((le_abs_self _).trans (abs_le_length (R.mulVec v) i)).trans
    ((length_mulVec_le R v).trans (mul_le_mul_of_nonneg_right (h t ht) (length_nonneg v)))
  rw [hR,Pi.sub_apply] at hx
  have hct : k * length₂ v ≤ C * v i := by
    have he' : C * v j = k*(length₂ v + 1) := div_mul_cancel₀ _ (hv j).ne'
    exact le_trans (by linarith only [he',hk]) (mul_le_mul_of_nonneg_left
      (hj i (Finset.mem_univ _)) hc.le)
  linarith only [hx,mul_le_mul_of_nonneg_right hct (pow_nonneg ht.1 3),
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (C*t^3)) (hv i).le]

theorem X_translate (L : Family m d) (w : List (Fin m)) (t r : ℝ) :
    X (translate r L) w t = Real.exp (r*(2*w.length*t)) • X L w t := by
  have he : cycle (translate r L) w t = shiftWord r (cycle L w t) := by
    simp [cycle,shiftWord,equalHolds,translate,Function.comp_def]
  rw [X,he,endpoint_shiftWord,cycle_elapsed]
  rfl

structure Scheme (L : Family m d) (r : ℝ) (w : List (Fin m)) (x : Vec d) (C : ℝ) : Prop where
  len : 0 < w.length
  pos : ∀ i, 0 < x i
  cp : 0 < C
  step : ∀ t ∈ Ioc (0:ℝ) 1, EntryNN (X L w t) ∧
    ∀ i, (X L w t).mulVec x i ≤ Real.exp (r*(2*w.length*t)+C*t^3) * x i

theorem make_scheme [NeZero d] (L : Family m d) (hw : w.Nodup) (hl : 0 < w.length)
    (hm : ∀ i, Metzler (L i)) {r : ℝ} {v : Vec d} (hv : ∀ i, 0 < v i)
    (he : (mix (translate (-r) L) (massOn w.toFinset)).mulVec v = 0) :
    ∃ C, Scheme L r w v C := by
  obtain ⟨C,hc,h⟩ := X_upper _ hw hl hv he
  refine ⟨C,hl,hv,hc,fun t ht =>
    ⟨(cycle_legal L w (c := .free) ⟨ht.1,trivial⟩).endpoint_nn hm,fun i => ?_⟩⟩
  have hx := h t ⟨ht.1.le,ht.2⟩ i
  rw [X_translate,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,neg_mul,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _),← mul_assoc,← Real.exp_add] at hx
  exact hx


theorem Scheme.upper [NeZero d] {r C : ℝ} {x : Vec d} (S : Scheme L r w x C)
    (hm : 0 < m) {Δ : ℝ} (hd : 0 < Δ) (hd' : Δ ≤ 1) :
    optimal L .listed (.dwell Δ) - r ≤ C * Δ^2 := by
  have hw := cycle_legal L w (t := Δ) (c := .dwell Δ) ⟨hd,le_rfl⟩
  have ht : 0 < elapsed (cycle L w Δ) := by
    rw [cycle_elapsed]; exact mul_pos (mul_pos (by norm_num) (by exact_mod_cast S.len)) hd
  obtain ⟨h₁,h₂⟩ := S.step Δ ⟨hd,hd'⟩
  have h := hw.optimal_le_radius hm ht
  have he := Real.log_le_log (radius_pos (endpoint_unit _)) (h₁.radius_le S.pos h₂)
  rw [Real.log_exp] at he
  rw [sub_le_iff_le_add]
  refine h.trans ((div_le_iff₀ ht).mpr ?_)
  rw [cycle_elapsed]
  refine he.trans ?_
  have hl : (1:ℝ) ≤ w.length := by exact_mod_cast S.len
  linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ 2*(w.length:ℝ) by linarith)
    (mul_nonneg S.cp.le (pow_nonneg hd.le 3))]

end Dwell
end OpenLoop
end
