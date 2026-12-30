module

public import OpenSwitch.Proofs.TurnAlgorithm

/-!
Test the determinant along the part of a planar segment where the trace is negative.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Plane

def positiveAt (p : Curve) (x : ℚ) := 0 < p.1*x^2 + p.2.1*x + p.2.2
def onSegment (p : Curve) (u : ℚ) :=
  positiveAt p 0 ∨ positiveAt p u ∨ (0 ≤ center p ∧ center p ≤ u ∧ positiveAt p (center p))

theorem pos_at (p : Curve) (x : ℚ) : positiveAt p x ↔ 0 < atX p x := by
  unfold positiveAt atX
  norm_cast

theorem segment_iff (p : Curve) (u : ℚ) (hu : 0 ≤ u) :
    onSegment p u ↔ ∃ t ∈ Icc (0:ℝ) u, 0 < atX p t := by
  have hu' : (0:ℝ) ≤ u := by exact_mod_cast hu
  unfold onSegment
  simp only [pos_at,Rat.cast_zero]
  constructor
  · rintro (h|h|⟨ha,hb,h⟩)
    · exact ⟨0,⟨le_rfl,hu'⟩,h⟩
    · exact ⟨_,⟨hu',le_rfl⟩,h⟩
    · exact ⟨_,⟨by exact_mod_cast ha,by exact_mod_cast hb⟩,h⟩
  rintro ⟨t,⟨ht,ht'⟩,h⟩
  by_cases ha : 0 ≤ (p.1:ℝ)
  · unfold atX at *
    rcases le_total 0 ((p.1:ℝ)*t+p.2.1) with hb|hb
    · right; left
      have hv : 0 ≤ (p.1:ℝ)*(u+t)+p.2.1 := by nlinarith [mul_nonneg ha hu']
      linarith [mul_nonneg (sub_nonneg.mpr ht') hv]
    · left
      linarith [mul_nonpos_of_nonneg_of_nonpos ht hb]
  have he (x : ℝ) : atX p x =
      atX p (center p) + (p.1:ℝ)*(x-center p)^2 := by
    have hn : (p.1:ℝ) ≠ 0 := (lt_of_not_ge ha).ne
    unfold atX center
    push_cast
    field_simp; ring
  rw [he t] at h
  by_cases hx : (center p : ℝ) < 0
  · left
    rw [he 0]
    have hl : ((0:ℝ)-center p)^2 ≤ (t-center p)^2 := by
      rw [sq_le_sq₀ (by linarith) (by linarith)]; linarith
    linarith [mul_le_mul_of_nonpos_left hl (lt_of_not_ge ha).le]
  by_cases hy : (u : ℝ) < center p
  · right; left
    rw [he u]
    have hl : ((u:ℝ)-center p)^2 ≤ (t-center p)^2 := by
      rw [← neg_sq,← neg_sq (t-_),sq_le_sq₀ (by linarith) (by linarith)]; linarith
    linarith [mul_le_mul_of_nonpos_left hl (lt_of_not_ge ha).le]
  right; right
  exact ⟨by exact_mod_cast le_of_not_gt hx,by exact_mod_cast le_of_not_gt hy,
    by linarith [mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge ha).le (sq_nonneg (t-(center p:ℝ)))]⟩

def traceEnd (r s : ℚ) := if s ≤ 0 then 1 else -r/(s-r)
def traceAt (r s : ℚ) (t : ℝ) := (1-t)*r+t*s

theorem trace_bounds {r s : ℚ} (hr : r < 0) :
    let u := (traceEnd r s : ℝ)
    0 < u ∧ u ≤ 1 ∧
    (∀ t : ℝ, 0 ≤ t → t < u → traceAt r s t < 0) ∧
    (∀ t : ℝ, t ≤ 1 → traceAt r s t < 0 → t ≤ u) := by
  have hr' : (r:ℝ) < 0 := by exact_mod_cast hr
  simp only [traceEnd,traceAt]
  split
  · next h =>
    have hs : (s:ℝ) ≤ 0 := by exact_mod_cast h
    push_cast
    refine ⟨zero_lt_one,le_rfl,?_,fun _ h _ => h⟩
    intro t ht hu
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hu) hr')
      (mul_nonpos_of_nonneg_of_nonpos ht hs)
  · next h =>
    have hs : 0 < (s:ℝ) := by exact_mod_cast lt_of_not_ge h
    have hd : 0 < (s:ℝ)-r := by linarith
    push_cast
    refine ⟨by exact div_pos (neg_pos.mpr hr') hd,(div_le_iff₀ hd).mpr (by linarith),?_,?_⟩
    · intro t _ ht; rw [lt_div_iff₀ hd] at ht; linarith
    · intro t _ ht; rw [le_div_iff₀ hd]; linarith

theorem trace_segment {r s : ℚ} (hr : r < 0) (p : Curve) :
    onSegment p (traceEnd r s) ↔
      ∃ t ∈ Icc (0:ℝ) 1, traceAt r s t < 0 ∧ 0 < atX p t := by
  obtain ⟨hu,hv,h1,h2⟩ := trace_bounds (s := s) hr
  rw [segment_iff p _ (by exact_mod_cast hu.le)]
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,hp⟩
    rcases ht'.lt_or_eq with h|rfl
    · exact ⟨t,⟨ht,ht'.trans hv⟩,h1 t ht h,hp⟩
    have hc : Continuous (atX p) := by unfold atX; fun_prop
    have hh : ∀ᶠ t in 𝓝[<] (traceEnd r s : ℝ), 0 < atX p t :=
      (hc.continuousAt.tendsto.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds
    have he : ∀ᶠ t in 𝓝[<] (traceEnd r s : ℝ), t ∈ Ioo 0 (traceEnd r s : ℝ) :=
      Ioo_mem_nhdsLT hu
    obtain ⟨x,hx,hy⟩ := (hh.and he).exists
    exact ⟨x,⟨hy.1.le,hy.2.le.trans hv⟩,h1 x hy.1.le hy.2,hx⟩
  · rintro ⟨t,⟨ht,h1⟩,h2',hp⟩
    exact ⟨t,⟨ht,h2 t h1 h2'⟩,hp⟩
end Plane

end OpenLoop
end
