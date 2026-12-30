module

public import OpenSwitch.Proofs.Tensor

/-!
Homogenize a strict polynomial test and express it as a perturbation of the constant simplex
sum.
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


def total (P : SumR ℕ) (p : Vec m) := ∑ q : Fin 11 → Fin m, (coeff P q : ℝ) * mon p q
def perturb (P : SumR ℕ) (p : Vec m) :=
  ∑ q : Fin 11 → Fin m, (correction P q : ℝ) * mon p q

theorem distribute (p : Vec m) (a : Term ℕ) (h : a.2.length ≤ 11) :
    (∑ q : Fin 11 → Fin m, (contribution a q : ℝ) * mon p q) =
      term (probe p) a * baseValue p ^ (11-a.2.length) := by
  simp only [contribution,mon,Rat.cast_mul,Rat.cast_intCast,Rat.cast_prod,mul_assoc,
    ← Finset.prod_mul_distrib,← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (i : Fin 11) (j : Fin m) => (slot a.2 i j:ℝ)*p j)]
  change (a.1:ℝ) * (∏ r : Fin 11, slotVal p a.2 r) = _
  rw [slotProduct p a.2 h,term,mul_assoc]

theorem total_eq {p : Vec m} (hp : Simplex p) (P : SumR ℕ) :
    total P p = 1 + perturb P p / (divisor P : ℝ) := by
  have ht : (∑ q : Fin 11 → Fin m, mon p q) = 1 := by
    unfold mon
    rw [← Fintype.prod_sum (fun _ : Fin 11 => p)]
    simp [hp.2]
  simp only [total,coeff,Rat.cast_add,Rat.cast_one,Rat.cast_div,add_mul,one_mul,
    div_mul_eq_mul_div,Finset.sum_add_distrib,ht,← Finset.sum_div,perturb]

theorem perturb_cons (a : Term ℕ) (P : SumR ℕ) (p : Vec m) (h : a.2.length ≤ 10) :
    perturb (a::P) p = term (probe p) a * baseValue p ^ (11-a.2.length) + perturb P p := by
  simp only [perturb,show ∀ q : Fin 11 → Fin m, correction (a::P) q =
    contribution a q + correction P q from fun _ => rfl,Rat.cast_add,add_mul,
    Finset.sum_add_distrib,distribute p a (by omega)]

theorem perturb_zero {P : SumR ℕ} (h : Low 10 P) {p : Vec m} (hp : baseValue p = 0) :
    perturb P p = 0 := by
  induction P with
  | nil => simp [perturb,correction]
  | cons a P ih =>
    have he := h a (by simp)
    have hl : 11-a.2.length ≠ 0 := by omega
    rw [perturb_cons a P p he,hp,zero_pow hl,mul_zero,zero_add]
    exact ih fun t ht => h _ (List.mem_cons_of_mem _ ht)

def unpackPoint (p : Vec m) (i : ℕ) := probe p i / baseValue p
theorem perturb_pos {P : SumR ℕ} (h : Low 10 P) {p : Vec m} (hp : 0 < baseValue p) :
    perturb P p = val P (unpackPoint p) * baseValue p ^ 11 := by
  induction P with
  | nil => simp [perturb,correction]
  | cons a P ih =>
    have he := h a (by simp)
    rw [perturb_cons a P p he,ih fun t ht => h _ (List.mem_cons_of_mem _ ht),val_cons,add_mul]
    have hu (l : List ℕ) : (l.map (unpackPoint p)).prod =
        (l.map (probe p)).prod / baseValue p ^ l.length := by
      induction l <;> simp [*,unpackPoint,pow_succ,div_mul_div_comm,mul_comm]
    rw [term,term,hu,pow_sub₀ _ hp.ne' (show a.2.length ≤ 11 by omega)]
    ring


theorem negative_test {P : SumR ℕ} (h : Low 10 P) {p : Vec m} (hp : Simplex p) :
    total P p < 1 ↔ 0 < baseValue p ∧ val P (unpackPoint p) < 0 := by
  have hd : 0 < (divisor P:ℝ) := by exact_mod_cast divisor_pos P
  have ht : 0 ≤ baseValue p := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by split <;> norm_num) (hp.1 _)
  rw [total_eq hp,add_lt_iff_neg_left,div_lt_iff₀ hd,zero_mul]
  rcases ht.eq_or_lt with he|he
  · simp [perturb_zero h he.symm,he.symm]
  · rw [perturb_pos h he,and_iff_right he]
    simpa using (mul_lt_mul_iff_left₀ (pow_pos he 11) (b:=val P (unpackPoint p)) (c:=0))

end StrictReal
end OpenLoop
end
