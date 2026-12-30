module

public import OpenSwitch.Proofs.Sparse
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Differentiate the quartic objective with a sixth-power penalty and bound the coefficients of
the gradient.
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


abbrev Word (n : ℕ) := List (Fin n)
abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Form (n : ℕ) := SumR (Fin n)

def mono (l : Word n) (x : Point n) := (l.map x).prod
def magnitude {α : Type} (P : SumR α) := (P.map fun t => t.1.natAbs).sum
def derivTerm (i : Fin n) (t : Term (Fin n)) : Term (Fin n) :=
  if i ∈ t.2 then (t.1*(t.2.count i:ℤ),t.2.erase i) else (0,[])
def gradient (P : Form n) (i : Fin n) := P.map (derivTerm i)

def penalty (x : Point n) := ∑ i, x i ^ 6
def objective (P : Form n) (w : ℝ) (x : Point n) := 6*w*val P x + penalty x
def Stationary (P : Form n) (w : ℝ) (x : Point n) :=
  ∀ i, x i ^ 5 = -w * val (gradient P i) x

@[simp] theorem mono_nil (x : Point n) : mono [] x = 1 := rfl
@[simp] theorem mono_cons (l : Word n) (i : Fin n) (x : Point n) :
    mono (i::l) x = x i * mono l x := rfl
@[simp] theorem mono_append (l v : Word n) (x : Point n) :
    mono (l++v) x = mono l x * mono v x := by simp [mono]
@[simp] theorem mono_rep (i : Fin n) (k : ℕ) (x : Point n) :
    mono (List.replicate k i) x = x i ^ k := by simp [mono]

theorem mono_erase {l : Word n} {i : Fin n} (h : i ∈ l) (x : Point n) :
    mono l x = x i * mono (l.erase i) x := ((List.perm_cons_erase h).map x).prod_eq

theorem mono_deriv (i : Fin n) (l : Word n) (x : Point n) :
    HasDerivAt (fun t => mono l (Function.update x i t))
      ((l.count i:ℝ) * mono (l.erase i) x) (x i) := by
  induction l with
  | nil => simp; exact hasDerivAt_const ..
  | cons j l ih =>
    by_cases hj : j = i
    · subst j
      simp only [mono_cons,Function.update_self,List.erase_cons_head,List.count_cons_self,
        Nat.cast_add,Nat.cast_one]
      have hh := (hasDerivAt_id' (x i)).mul ih
      rw [Function.update_eq_self] at hh
      convert hh using 1
      by_cases hm : i ∈ l
      · linear_combination (l.count i:ℝ) * mono_erase hm x
      · simp [List.count_eq_zero_of_not_mem hm]
    · simp only [mono_cons,Function.update_of_ne hj,List.erase_cons_tail (by simpa : ¬ (j == i)),
        List.count_cons,show (j == i) = false from beq_eq_false_iff_ne.mpr hj, Bool.false_eq_true,
        ite_false,add_zero]
      convert ih.const_mul (x j) using 1
      ring

theorem val_deriv (P : Form n) (i : Fin n) (x : Point n) :
    HasDerivAt (fun t => val P (Function.update x i t)) (val (gradient P i) x) (x i) := by
  induction P with
  | nil => simp [gradient]; exact hasDerivAt_const ..
  | cons a P ih =>
    have he : term x (derivTerm i a) = a.1 * ((a.2.count i:ℝ) * mono (a.2.erase i) x) := by
      by_cases h : i ∈ a.2
      · simp [derivTerm,h,term,mono,mul_assoc]
      · simp [derivTerm,h,term,List.count_eq_zero_of_not_mem h]
    exact (he.symm ▸ (mono_deriv i a.2 x).const_mul (a.1:ℝ) :
      HasDerivAt (fun t => term (Function.update x i t) a) (term x (derivTerm i a)) (x i)).add ih

theorem penalty_deriv (i : Fin n) (x : Point n) :
    HasDerivAt (fun t => penalty (Function.update x i t)) (6 * x i ^ 5) (x i) := by
  have hk : ∀ j ∈ Finset.univ, HasDerivAt (fun t => Function.update x i t j ^ 6)
      (if j = i then 6 * x i ^ 5 else 0) (x i) := by
    intro j _
    by_cases hj : j = i
    · subst j; simpa using (hasDerivAt_id' (x i)).fun_pow 6
    · simp [hj]; exact hasDerivAt_const ..
  simpa [penalty] using HasDerivAt.fun_sum hk

theorem stationary {P : Form n} {w : ℝ} {x : Point n}
    (h : ∀ y, objective P w x ≤ objective P w y) : Stationary P w x := by
  intro i
  have hm : IsLocalMin (fun t => objective P w (Function.update x i t)) (x i) :=
    Eventually.of_forall fun t => by
      simpa only [Function.update_eq_self] using h (Function.update x i t)
  have he := hm.hasDerivAt_eq_zero (((val_deriv P i x).const_mul (6*w)).add (penalty_deriv i x))
  linarith


theorem low_gradient {P : Form n} (h : Low 4 P) (i : Fin n) : Low 3 (gradient P i) := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  have hl := h a ha
  unfold derivTerm
  split
  · next hi => simp only [List.length_erase_of_mem hi]; omega
  · simp

@[simp] theorem mag_nil {α : Type} : magnitude ([] : SumR α) = 0 := rfl
@[simp] theorem mag_cons {α : Type} (a : Term α) (P : SumR α) :
    magnitude (a::P) = a.1.natAbs + magnitude P := rfl
theorem mag_gradient {P : Form n} (h : Low 4 P) (i : Fin n) :
    magnitude (gradient P i) ≤ 4 * magnitude P := by
  induction P with
  | nil => simp [gradient]
  | cons a P ih =>
    rw [show gradient (a::P) i = derivTerm i a :: gradient P i by rfl,mag_cons,mag_cons,
      Nat.mul_add]
    refine Nat.add_le_add ?_ (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
    unfold derivTerm
    split
    · simp only [Int.natAbs_mul,Int.natAbs_natCast]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (List.count_le_length.trans (h a (by simp)))
    · simp

end StrictReal
end OpenLoop
end
