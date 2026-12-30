module

public import OpenSwitch.Proofs.JacobiDet
public import OpenSwitch.Proofs.RationalFold

/-!
Bound bit lengths throughout the trace recurrence for characteristic coefficients.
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


theorem sum_bound (f : Fin n → ℤ) (h : ∀ i, (f i).natAbs ≤ m) :
    (∑ i, f i).natAbs ≤ n*m := by
  refine (Int.natAbs_sum_le ..).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (f i).natAbs) m (fun i _ => h i)

def rateBits (n b : ℕ) := n+1+n+b
def workingBits (n b : ℕ) := rateBits n b*n+1

theorem size_estimate {A : IntMat n} {b : ℕ} (h : ∀ i j, (A i j).natAbs ≤ 2^b) (k : ℕ) :
    (detCoeff A k).natAbs ≤ 2^(rateBits n b*k) ∧
    ∀ i j, (adjCoeff A k i j).natAbs ≤ 2^(rateBits n b*k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,pow_zero,detCoeff_zero,adjCoeff_zero]
    refine ⟨by norm_num,fun i j => ?_⟩
    by_cases e : i = j <;> simp [Matrix.one_apply,e]
  | succ k ih =>
    let a := 2^(rateBits n b*k)
    let B := adjCoeff A k * A
    let u := n * (a*2^b)
    have hu (i j) : (B i j).natAbs ≤ u := by
      rw [show B = adjCoeff A k * A by rfl,Matrix.mul_apply]
      exact sum_bound _ fun t => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ih.2 i t) (h t j)
    have ht : B.trace.natAbs ≤ n*u := sum_bound (fun i => B i i) fun i => hu i i
    have hh : (detCoeff A (k+1)).natAbs ≤ n*u := by
      have e := congrArg Int.natAbs (recurrence_trace A k)
      rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at e
      exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans (e.trans_le ht)
    have hb : n*u+u ≤ 2^(rateBits n b*(k+1)) := by
      rw [← Nat.succ_mul,Nat.mul_succ,pow_add]
      change (n+1)*(n*(a*2^b)) ≤ a * 2^(n+1+n+b)
      rw [pow_add,pow_add]
      exact (Nat.mul_le_mul Nat.lt_two_pow_self.le
        (Nat.mul_le_mul_right (a*2^b) Nat.lt_two_pow_self.le)).trans (by ring_nf; exact le_rfl)
    refine ⟨hh.trans ((Nat.le_add_right ..).trans hb),fun i j => ?_⟩
    rw [adjCoeff_succ,Matrix.add_apply]
    apply (Int.natAbs_add_le ..).trans
    refine (Nat.add_le_add ?_ (hu i j)).trans hb
    by_cases e : i = j <;> simp [e,hh]

def rationals (A : IntMat n) : RatMat n := A.map fun x => (x:ℚ)
def state (A : IntMat n) (k : ℕ) :=
  ((detCoeff A k : ℚ),rows (rationals (adjCoeff A k)))
def linearWeight (n u : ℕ) := n*(2*u+1)
def stateWeight (n b : ℕ) :=
  let z := 2*(3+workingBits n b)+2
  2*z+1+linearWeight n (linearWeight n z)

theorem ofFn_weight {α : Type} [Glyph α] {f : Fin n → α} (h : ∀ i, weight (f i) ≤ m) :
    weight (List.ofFn f) ≤ linearWeight n m := by
  have he : ∀ x ∈ List.ofFn f, weight x ≤ m := by
    intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact h i
  simpa [linearWeight] using wt_bound he

theorem weight_state {A : IntMat n} {b : ℕ} (h : ∀ i j, (A i j).natAbs ≤ 2^b)
    {k : ℕ} (hk : k ≤ n) : weight (state A k) ≤ stateWeight n b := by
  have hf (z : ℤ) (hz : z.natAbs ≤ 2^(rateBits n b*k)) :
      weight (z:ℚ) ≤ 2*(3+workingBits n b)+2 := by
    have hq := Nat.size_le_size hz
    rw [Nat.size_pow] at hq
    have ht := Nat.mul_le_mul_left (rateBits n b) hk
    rw [wt_rat,Rat.num_intCast,Rat.den_intCast,show Nat.size 1 = 1 by decide]
    unfold workingBits
    omega
  obtain ⟨hd,ha⟩ := size_estimate h k
  rw [state,wt_pair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hf _ hd)) _)
    (ofFn_weight fun i => ofFn_weight fun j => hf _ (ha i j))

end Decision
end OpenLoop
end
