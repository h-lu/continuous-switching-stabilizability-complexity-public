module

public import OpenSwitch.Proofs.DigitMacros

/-!
Control the coefficient weight of polynomial representatives of periodic digits under
individual operations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Digit
open GraphCode GraphCode.Code Relation Polynomial

variable {z t u : FractionZ} {P Q R S a b : Poly} {e : ℤ}

variable {c d g : Script} {U V : FractionZ → Prop} {H : Prop}

theorem weight_range (h : P.natDegree < n) :
    weightZ P = ∑ i ∈ Finset.range n, (P.coeff i).natAbs := by
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr ((le_natDegree_of_mem_supp _ hi).trans_lt h)
  · intro i _ hi
    simpa [mem_support_iff] using hi

theorem w_add (P Q : Poly) : weightZ (P+Q) ≤ weightZ P + weightZ Q := by
  let n := (P+Q).natDegree+P.natDegree+Q.natDegree+1
  rw [weight_range (n := n) (by unfold n; omega),weight_range (P := P) (n := n) (by unfold n; omega),
    weight_range (P := Q) (n := n) (by unfold n; omega),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

theorem w_sub (P Q : Poly) : weightZ (P-Q) ≤ weightZ P + weightZ Q := by
  let n := (P-Q).natDegree+P.natDegree+Q.natDegree+1
  rw [weight_range (n := n) (by unfold n; omega),weight_range (P := P) (n := n) (by unfold n; omega),
    weight_range (P := Q) (n := n) (by unfold n; omega),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_sub]; exact Int.natAbs_sub_le _ _

@[simp] theorem w_one : weightZ 1 = 1 := by
  rw [weight_range (n := 1) (by simp)]
  simp

@[simp] theorem w_X (P : Poly) : weightZ (X*P) = weightZ P := by
  let n := (X*P).natDegree+P.natDegree+1
  rw [weight_range (n := n+1) (by unfold n; omega),weight_range (P := P) (n := n)
    (by unfold n; omega),Finset.sum_range_succ']
  simp [coeff_X_mul]

@[simp] theorem w_D (n : ℕ) : weightZ (D n) = 1 := by
  induction n with
  | zero => simp [D₀]
  | succ n ih => rw [D_add,D₁,mul_comm,w_X,ih]

theorem w_C (e : ℤ) (P : Poly) : weightZ (C e*P) = e.natAbs*weightZ P := by
  let n := (C e*P).natDegree+P.natDegree+1
  rw [weight_range (n := n) (by unfold n; omega),weight_range (P := P) (n := n)
    (by unfold n; omega),Finset.mul_sum]
  simp [Int.natAbs_mul]

theorem w_D_mul (n : ℕ) (P : Poly) : weightZ (X^n*P) = weightZ P := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,w_X,ih]

theorem w_sum (F : ℕ → Poly) (s : Finset ℕ) :
    weightZ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, weightZ (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [weightZ]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx,Finset.sum_insert hx]
    exact (w_add _ _).trans (Nat.add_le_add_left ih _)

theorem w_mul (P Q : Poly) : weightZ (P*Q) ≤ weightZ P * weightZ Q := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow,Finset.sum_mul]
  apply (w_sum _ _).trans
  simp only [mul_assoc,w_C,w_D_mul]
  rw [← Finset.sum_mul]
  exact le_rfl

def Sized (B : ℕ) (z : FractionZ) : Prop :=
  ∃ s, EquivalentZ z s ∧ weightZ s.1 ≤ B ∧ weightZ s.2 ≤ B

variable {B B' : ℕ}
theorem Sized.mono (h : Sized B z) (hb : B ≤ B') : Sized B' z :=
  h.imp fun _ hs => ⟨hs.1,hs.2.1.trans hb,hs.2.2.trans hb⟩

theorem period_size (h : Period n z) (hn : 0 < n) : Sized 2 z := by
  refine ⟨periodic n,h.eq (period_rep hn),?_,?_⟩
  · change weightZ (D (n-1)) ≤ 2
    simp
  · exact (w_sub 1 (D n)).trans (by simp)

theorem lift_step (h : EquivalentZ z u) (ht : Run digitMove (del a e b) z t) :
    ∃ N : Poly, X*N = u.1-C e*(u.2+X*a*u.1) ∧ EquivalentZ t (N,u.2+X*a*u.1+X*b*N) := by
  obtain ⟨v,hv⟩ := del_exists a b (show normed u from h.2.1)
    ((eq_digit h).symm.trans (del_digit ht))
  have hr : Rep u (X*u.1) u.2 := ⟨h.2.1,h.2.1,rfl⟩
  have he := (del_out (hr.change (eq_symm h)) ht).eq (del_out hr hv)
  obtain ⟨_,_,N,hN,hn⟩ := hv
  exact ⟨N,hN,eq_trans he (eq_symm hn)⟩

theorem strip_size (h : Sized B z) (ht : Run digitMove strip z t) : Sized B t := by
  obtain ⟨u,hu,hp,hq⟩ := h
  obtain ⟨N,hN,hn⟩ := lift_step hu ht
  simp at hN hn
  exact ⟨_,hn,by rw [← w_X N,hN]; exact hp,hq⟩

theorem del_size (a b : Poly) (e : ℤ) (B : ℕ) :
    ∃ B' : ℕ, B ≤ B' ∧ ∀ z t, Sized B z → Run digitMove (del a e b) z t → Sized B' t := by
  let L := B+weightZ a*B
  let A := B+e.natAbs*L
  refine ⟨B+A+(L+weightZ b*A),by omega,?_⟩
  rintro z t ⟨u,hu,hp,hq⟩ ht
  obtain ⟨N,hN,hn⟩ := lift_step hu ht
  have hl : weightZ (u.2+X*a*u.1) ≤ L :=
    (w_add _ _).trans (Nat.add_le_add hq
      ((w_mul _ _).trans (by rw [w_X]; exact Nat.mul_le_mul_left _ hp)))
  have ha : weightZ N ≤ A := by
    rw [← w_X N,hN]
    apply (w_sub _ _).trans
    rw [w_C]
    exact Nat.add_le_add hp (Nat.mul_le_mul_left _ hl)
  refine ⟨_,hn,ha.trans (by omega),?_⟩
  apply (w_add _ _).trans
  exact (Nat.add_le_add hl ((w_mul _ _).trans (by rw [w_X]; exact Nat.mul_le_mul_left _ ha))).trans
    (Nat.le_add_left _ _)

end Digit
end OpenLoop
end
