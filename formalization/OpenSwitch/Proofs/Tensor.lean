module

public import OpenSwitch.Proofs.StrictDegree
public import OpenSwitch.Proofs.RationalFold
public import OpenSwitch.Proofs.FiniteTime

/-!
Represent a homogeneous perturbation by positive rational weights indexed by eleven letter
positions.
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


/-- A slot selects one of the two signed copies of a variable, or the homogenizing coordinate. -/
def plusAt (i : ℕ) := 2*i+1
def minusAt (i : ℕ) := 2*i+2
def selector (i j : ℕ) : ℚ :=
  (if j = plusAt i then 1 else 0) - (if j = minusAt i then 1 else 0)
def slot (l : List ℕ) (r j : ℕ) : ℚ :=
  if r < l.length then selector (l.getD r 0) j else if j = 0 then 1 else 0
def contribution (a : Term ℕ) (q : Fin d → Fin m) : ℚ :=
  a.1 * ∏ r : Fin d, slot a.2 r (q r)
def correction (P : SumR ℕ) (q : Fin d → Fin m) :=
  (P.map fun a => contribution a q).sum
def divisor (P : SumR ℕ) : ℚ := (magnitude P : ℚ) + 1
def coeff (P : SumR ℕ) (q : Fin d → Fin m) : ℚ := 1 + correction P q / divisor P

theorem divisor_pos (P : SumR ℕ) : 0 < divisor P := by unfold divisor; positivity
theorem slot_bound (l : List ℕ) (r j : ℕ) : |slot l r j| ≤ 1 := by
  unfold slot selector
  split_ifs <;> norm_num

theorem correction_bound (P : SumR ℕ) (q : Fin d → Fin m) :
    |correction P q| ≤ (magnitude P : ℚ) := by
  induction P with
  | nil => simp [correction]
  | cons a P ih =>
    have hg : |contribution a q| ≤ (a.1.natAbs : ℚ) := by
      rw [contribution,abs_mul,Finset.abs_prod]
      have he : (∏ r : Fin d, |slot a.2 r (q r)|) ≤ (1:ℚ) := by
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => slot_bound a.2 i (q i))
      simpa using mul_le_mul_of_nonneg_left he (abs_nonneg (a.1:ℚ))
    rw [show correction (a::P) q = contribution a q + correction P q from rfl,mag_cons,Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add hg ih)

theorem coeff_pos (P : SumR ℕ) (q : Fin d → Fin m) : 0 < coeff P q := by
  have h := (abs_le.mp (correction_bound P q)).1
  have he : -1 < correction P q / divisor P := by
    rw [lt_div_iff₀ (divisor_pos P)]
    unfold divisor; linarith
  unfold coeff; linarith

def probe (p : Vec m) (i : ℕ) := ∑ j : Fin m, (selector i j : ℝ) * p j
def baseValue (p : Vec m) := ∑ j : Fin m, (if j.val = 0 then (1:ℝ) else 0) * p j
def mon (p : Vec m) (q : Fin d → Fin m) := ∏ r : Fin d, p (q r)
def slotVal (p : Vec m) (l : List ℕ) (r : ℕ) := ∑ j : Fin m, (slot l r j : ℝ) * p j

theorem slot0 (p : Vec m) (a : ℕ) (l : List ℕ) : slotVal p (a::l) 0 = probe p a := by
  simp [probe,slotVal,slot]
theorem slot_next (p : Vec m) (a : ℕ) (l : List ℕ) (r : ℕ) :
    slotVal p (a::l) (r+1) = slotVal p l r := by simp [slotVal,slot]

theorem slotProduct (p : Vec m) (l : List ℕ) (h : l.length ≤ d) :
    (∏ r : Fin d, slotVal p l r) =
      (l.map (probe p)).prod * baseValue p ^ (d-l.length) := by
  induction l generalizing d with
  | nil =>
    have h0 (r : ℕ) : slotVal p [] r = baseValue p := by simp [slotVal,baseValue,slot,apply_ite]
    simp [h0]
  | cons a l ih =>
    cases d with
    | zero => simp at h
    | succ d =>
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero,Fin.val_succ,slot0,slot_next,List.length_cons,Nat.succ_sub_succ,
        List.map_cons,List.prod_cons]
      rw [ih (by simp at h; exact h),mul_assoc]

end StrictReal
end OpenLoop
end
