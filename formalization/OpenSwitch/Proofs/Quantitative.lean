module

public import OpenSwitch.Proofs.ObjectiveMinimum

/-!
Separate the cases of a zero and strict positivity by uniform bounds on the penalized minimum.

At a zero of the quartic, the penalty alone bounds the minimum for every weight. The equation
for stationary values excludes a whole interval between the effective ceiling and that possibly
very large penalty when the weight tends to infinity. If the quartic is everywhere positive,
any smaller value would force a stationary point at the chosen level at an even larger weight.
Specializing the same equation at that level excludes this second possibility.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace StrictReal
open Timed


def valueCeil (n m : ℕ) := detLimit (countNodes n) (1+rowLimit n m) + 1
def inputCeil (n m k : ℕ) := detLimit (countNodes n) (k+rowLimit n m) + 1

variable {P : Form n}

/-- A uniform ceiling, independent of the size of the given real zero. -/
theorem small_at_zero (h : Low 4 P) (hp : Nonneg P) {a : Point n} (ha : val P a = 0)
    {k : ℕ} (hk : valueCeil n (magnitude P) ≤ k) (w : ℝ) :
    ∃ x, objective P w x < k := by
  obtain ⟨A,hA,hE⟩ := critical_matrix h
  have hL := mass_equation hA
  rw [nodes] at hL
  have hb : mass (equation A).det + 1 ≤ k := (Nat.add_le_add_right hL 1).trans hk
  obtain ⟨B,hB⟩ := bounded_pairs (equation_ne A) (M := penalty a) (K := k)
    (by exact_mod_cast hb)
  let v := max (max B w) 0
  obtain ⟨x,hx⟩ := minimum hp (show 0 ≤ v from le_max_right ..)
  refine ⟨x,lt_of_le_of_lt (b:=objective P v x) ?_ ?_⟩
  · exact (show objective P w x ≤ objective P v x by
      have := mul_le_mul_of_nonneg_right (show w ≤ v from
        (le_max_right B w).trans (le_max_left ..)) (hp x)
      unfold objective; linarith)
  · have hh : objective P v x ≤ penalty a := by simpa [objective,ha] using hx a
    exact lt_of_not_ge fun ht =>
      hB v _ ((le_max_left B w).trans (le_max_left ..)) ht hh (hE _ _ (stationary hx))

theorem large_for_positive (h : Low 4 P) (hp : ∀ x, 0 < val P x)
    {k : ℕ} (hk : valueCeil n (magnitude P) ≤ k)
    {w : ℝ} (hw : (inputCeil n (magnitude P) k : ℝ) ≤ w) (x : Point n) :
    k ≤ objective P w x := by
  obtain ⟨A,hA,hE⟩ := critical_matrix h
  by_contra! ht
  obtain ⟨v,y,hv,hy,hs⟩ := crossing hp (le_trans (Nat.cast_nonneg _) hw) ht
  have he := hE v y hs
  rw [hy] at he
  refine large_no_root hA ?_ ?_ he
  · rw [nodes]; exact hk
  · rw [nodes]
    simpa only [inputCeil,Nat.cast_add,Nat.cast_one] using hw.trans hv

end StrictReal
end OpenLoop
end
