module

public import OpenSwitch.Proofs.ProjectionOpen

/-!
Bound the bit cost of rational evaluations and of dyadic samples at the required precision.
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


theorem rat_power (q : ℚ) : |(q:ℝ)| ≤ 2^(weight q) ∧
    ((q:ℝ) ≠ 0 → (2^(weight q) : ℝ)⁻¹ ≤ |(q:ℝ)|) := by
  have hu := Nat.size_le.mp ((le_max_left ..).trans (wt_height q))
  have hv := Nat.size_le.mp ((le_max_right ..).trans (wt_height q))
  have hU : |(q.num:ℝ)| ≤ 2^weight q := by
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast hu.le
  have hV : (q.den:ℝ) ≤ 2^weight q := by exact_mod_cast hv.le
  have hd : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
  have hp := zero_lt_one.trans_le hd
  refine ⟨?_,fun he => ?_⟩
  · rw [Rat.cast_def,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hU.trans (le_mul_of_one_le_right (by positivity) hd)
  · have hn : 1 ≤ |(q.num:ℝ)| := by
      have h : q ≠ 0 := fun e => he (by rw [e,Rat.cast_zero])
      exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.mpr h)
    rw [Rat.cast_def,abs_div,abs_of_pos hp,le_div_iff₀ hp]
    exact le_trans (inv_mul_le_one_of_le₀ hV (by positivity)) hn

def anyBits (x : ℝ) :=
  (pow_unbounded_of_one_lt (max |x| |x|⁻¹) (by norm_num : (1:ℝ) < 2)).choose

/-- Extension off rational sample points is used only for the open set argument. -/
def realSize (x : ℝ) :=
  if (rational x:ℝ) = x then weight (rational x) else anyBits x

theorem realSize_bound (x : ℝ) : |x| ≤ 2^(realSize x) ∧
    (x ≠ 0 → (2^(realSize x) : ℝ)⁻¹ ≤ |x|) := by
  unfold realSize
  split
  · next h =>
    have e := rat_power (rational x)
    rw [h] at e
    exact e
  · have h : max |x| |x|⁻¹ < 2^anyBits x :=
      (pow_unbounded_of_one_lt (max |x| |x|⁻¹) (by norm_num : (1:ℝ) < 2)).choose_spec
    exact ⟨(le_max_left ..).trans h.le,fun he =>
      (inv_le_comm₀ (by positivity) (abs_pos.mpr he)).mpr ((le_max_right ..).trans h.le)⟩

theorem Known.real_size {ι : Type} {c : ι → Bits} {f : ι → ℝ} (hf : Known c f) :
    Works c fun i => realSize (f i) :=
  hf.work.wt.eq fun i => by rw [realSize,ite_eq_left (hf.cast i)]

def totalBits (b : ℕ) (c : ℕ → ℝ) := ∑ j : Fin (b+1), realSize (c j)
def depth (b : ℕ) (c : ℕ → ℝ) := totalBits b c + totalBits b c + b + 2
def mesh (j : ℕ) : ℚ := (1/2:ℚ)^j
theorem mesh_pos (j : ℕ) : 0 < mesh j := pow_pos (by norm_num) _
theorem mesh_half (j : ℕ) : 2 * mesh (j+1) = mesh j := by
  unfold mesh; rw [pow_succ]; ring
theorem mesh_real (j : ℕ) : (mesh j:ℝ) = (2^j : ℝ)⁻¹ := by
  simp [mesh]

theorem bits_le_total {j b : ℕ} (c : ℕ → ℝ) (hj : j ≤ b) :
    realSize (c j) ≤ totalBits b c := Finset.single_le_sum
  (f:=fun k : Fin (b+1) => realSize (c k)) (fun _ _ => Nat.zero_le _)
  (Finset.mem_univ ⟨j,Nat.lt_succ_of_le hj⟩)

end Decision
end OpenLoop
end
