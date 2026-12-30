module

public import OpenSwitch.Proofs.PlaneMinimum

/-!
Reduce simultaneous inequalities of univariate degree at most two to explicit candidate points.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Plane

abbrev Curve := ℚ × ℚ × ℚ
def atX (q : Curve) (t : ℝ) : ℝ := q.1*t^2 + q.2.1*t + q.2.2
def discriminant (q : Curve) := q.2.1^2 - 4*q.1*q.2.2
def center (q : Curve) := -q.2.1 / (2*q.1)
def factorX (q : Curve) := 1 / (2*q.1)
def affineZero (q : Curve) := -q.2.2 / q.2.1
def vanishes (q : Curve) := q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 = 0

theorem root_cases {q : Curve} {t : ℝ} (hv : ¬ vanishes q) (ht : atX q t = 0) :
    t = (affineZero q : ℝ) ∨ 0 ≤ discriminant q ∧
      (t = (center q : ℝ) + factorX q * Real.sqrt (discriminant q) ∨
       t = (center q : ℝ) + (-factorX q : ℚ) * Real.sqrt (discriminant q)) := by
  unfold atX at ht
  by_cases ha : q.1 = 0
  · left
    have hb : q.2.1 ≠ 0 := by
      intro h
      simp [ha,h] at ht
      exact hv ⟨ha,h,ht⟩
    unfold affineZero
    push_cast
    rw [eq_div_iff (by exact_mod_cast hb)]
    simp only [ha,Rat.cast_zero,zero_mul,zero_add] at ht
    linarith
  have h : (discriminant q : ℝ) = (2*q.1*t+q.2.1)^2 := by
    unfold discriminant
    push_cast
    linear_combination -4*(q.1 : ℝ)*ht
  have hp : (0:ℝ) ≤ discriminant q := h.symm ▸ sq_nonneg _
  right
  refine ⟨by exact_mod_cast hp,?_⟩
  rw [h,Real.sqrt_sq_eq_abs]
  have hn : (q.1 : ℝ) ≠ 0 := by exact_mod_cast ha
  unfold center factorX
  push_cast
  rcases le_total 0 (2*(q.1 : ℝ)*t+q.2.1) with hl|hr
  · left; rw [abs_of_nonneg hl]; field_simp; ring
  · right; rw [abs_of_nonpos hr]; field_simp; ring

def Feasible (p : Fin m → Curve) (t : ℝ) : Prop := ∀ i, atX (p i) t ≤ 0

theorem sample (p : Fin m → Curve) :
    (∃ t, Feasible p t) ↔ Feasible p 0 ∨
    ∃ i, Feasible p (affineZero (p i)) ∨ 0 ≤ discriminant (p i) ∧
      (Feasible p ((center (p i) : ℝ) + factorX (p i) * Real.sqrt (discriminant (p i))) ∨
       Feasible p ((center (p i) : ℝ) + (-factorX (p i) : ℚ) * Real.sqrt (discriminant (p i)))) := by
  constructor
  · rintro ⟨t,ht⟩
    by_cases he : ∃ t, Feasible p t ∧ ∃ i, ¬vanishes (p i) ∧ atX (p i) t = 0
    · obtain ⟨x,hx,i,hv,h0⟩ := he
      right; use i
      rcases root_cases hv h0 with rfl|⟨hd,rfl|rfl⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hd,Or.inl hx⟩
      · exact Or.inr ⟨hd,Or.inr hx⟩
    left
    let s := {x | Feasible p x}
    have hc : IsClosed s := by
      change IsClosed {x : ℝ | ∀ i, atX (p i) x ≤ 0}
      rw [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_le (by unfold atX; fun_prop) continuous_const
    have ho : IsOpen s := by
      have hs : s = ⋂ i, {x | vanishes (p i) ∨ atX (p i) x < 0} := by
        ext x
        rw [mem_iInter]
        constructor
        · intro hx i
          exact or_iff_not_imp_left.mpr fun hv => lt_of_le_of_ne (hx i)
            (fun h => he ⟨x,hx,i,hv,h⟩)
        · intro hx i
          rcases hx i with ⟨ha,hb,hc⟩|h
          · simp [atX,ha,hb,hc]
          · exact h.le
      rw [hs]
      apply isOpen_iInter_of_finite
      intro i
      by_cases hv : vanishes (p i)
      · simp [hv]
      simp only [hv,false_or]
      exact isOpen_lt (by unfold atX; fun_prop) continuous_const
    have hu : s = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨t,ht⟩
    exact show (0:ℝ) ∈ s by rw [hu]; trivial
  · rintro (h|⟨i,h|⟨_,h|h⟩⟩) <;> exact ⟨_,h⟩

end Plane

end OpenLoop
end
