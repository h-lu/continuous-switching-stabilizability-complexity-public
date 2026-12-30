module

public import OpenSwitch.Proofs.Coded

/-!
Primitive recursive operations on rational vectors and matrices and their binary
representations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


abbrev Rect (n d : ℕ) := Matrix (Fin n) (Fin d) ℚ

def rectEquiv (n d : ℕ) : Rect n d ≃ (Fin n → QVec d) :=
  ⟨fun M i j => M i j,Matrix.of,fun _ => rfl,fun _ => rfl⟩

scoped instance rectPrim {n d : ℕ} : Primcodable (Rect n d) :=
  Primcodable.ofEquiv _ (rectEquiv n d)

namespace Calc
open Primrec
variable {α β : Type} [Primcodable α] [Primcodable β]

theorem fn {f : α → Fin d → β} (h : ∀ i, Primrec (fun a => f a i)) : Primrec f :=
  Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr h).swap

theorem atFn {f : α → Fin d → β} (h : Primrec f) (i : Fin d) : Primrec (fun a => f a i) :=
  Primrec.fin_app.comp h (const i)

theorem mat {M : α → Rect m d} (h : ∀ i j, Primrec fun a => M a i j) : Primrec M :=
  (Primrec.of_equiv_iff (rectEquiv m d)).mp (fn fun i => fn (h i))

theorem atM {M : α → Rect m d} (h : Primrec M) (i : Fin m) (j : Fin d) :
    Primrec (fun a => M a i j) :=
  atFn (atFn ((Primrec.of_equiv_iff (rectEquiv m d)).mpr h) i) j

theorem sum {ι : Type} (s : Finset ι) {f : α → ι → ℚ}
    (h : ∀ i ∈ s, Primrec fun a => f a i) : Primrec fun a => ∑ i ∈ s, f a i := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (α := α) (0:ℚ))
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert,Finset.sum_insert hi] at h ⊢
    exact rat_add.comp h.1 (ih h.2)

theorem qsq {f : α → ℚ} (h : Primrec f) : Primrec fun a => f a ^ 2 :=
  Search.rat_pow_pr h (const _)

theorem ceil : Primrec (Nat.ceil : ℚ → ℕ) := by
  refine (int_toNat.comp (int_neg.comp (int_div_nat.comp (int_neg.comp rat_num) rat_den))).of_eq ?_
  intro q; rw [← Int.ceil_toNat,Rat.ceil_def']

theorem mm {M : α → Rect m n} {N : α → Rect n d} (h : Primrec M) (g : Primrec N) :
    Primrec fun a => M a * N a := by
  apply mat; intro i j
  simp only [Matrix.mul_apply]
  exact sum _ fun k _ => rat_mul.comp (atM h i k) (atM g k j)

theorem mv {M : α → Rect m d} {v : α → QVec d} (h : Primrec M) (g : Primrec v) :
    Primrec fun a => (M a).mulVec (v a) := by
  apply fn; intro i
  simp only [Matrix.mulVec,dotProduct]
  exact sum _ fun k _ => rat_mul.comp (atM h i k) (atFn g k)

theorem vm {M : α → Rect m d} {v : α → QVec m} (h : Primrec v) (g : Primrec M) :
    Primrec fun a => Matrix.vecMul (v a) (M a) := by
  apply fn; intro i
  simp only [Matrix.vecMul,dotProduct]
  exact sum _ fun k _ => rat_mul.comp (atFn h k) (atM g k i)

theorem vscale {f : α → ℚ} {v : α → QVec d} (h : Primrec f) (g : Primrec v) :
    Primrec fun a => f a • v a :=
  fn fun i => rat_mul.comp h (atFn g i)

theorem scale {f : α → ℚ} {M : α → Rect m d} (h : Primrec f) (g : Primrec M) :
    Primrec fun a => f a • M a :=
  mat fun i j => rat_mul.comp h (atM g i j)

theorem det {M : α → RatMat 2} (h : Primrec M) : Primrec fun a => (M a).det := by
  simp only [Matrix.det_fin_two]
  exact rat_sub.comp (rat_mul.comp (atM h _ _) (atM h _ _)) (rat_mul.comp (atM h _ _) (atM h _ _))

theorem inverse {M : α → RatMat 2} (h : Primrec M) : Primrec fun a => (M a)⁻¹ := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.adjugate_fin_two]
  apply scale (rat_inv.comp (det h))
  apply mat
  intro i j; fin_cases i <;> fin_cases j <;> simp <;>
    first | exact atM h _ _ | exact rat_neg.comp (atM h _ _)

theorem matlist_prod : Primrec (List.prod : List (RatMat d) → RatMat d) :=
  (list_foldr (h := fun (_ : List (RatMat d)) v => v.1 * v.2)
    Primrec.id (const (1 : RatMat d)) (Primrec₂.mk (mm (fst.comp snd) (snd.comp snd)))).of_eq
    fun l => by induction l <;> simp_all

theorem rat_prod : Primrec (List.prod : List ℚ → ℚ) :=
  (list_foldr (h := fun (_ : List ℚ) v => v.1 * v.2)
    Primrec.id (const (1 : ℚ)) (Primrec₂.mk (rat_mul.comp (fst.comp snd) (snd.comp snd)))).of_eq
    fun l => by induction l <;> simp_all

theorem ofFn {v : α → Fin n → β} (h : Primrec v) : Primrec (fun a => List.ofFn (v a)) :=
  Primrec.list_ofFn fun i => atFn h i

theorem vector_out : Primrec (@vectorCode d) :=
  ((putList_pr ratCode_pr).comp (ofFn Primrec.id)).of_eq fun v => by
    simp [putList,vectorCode,Function.comp_def]

theorem rect_out : Primrec (@rectCode m d) := by
  have ho := Primrec.list_ofFn (f := fun i (M : Rect m d) => List.ofFn (M i))
    (fun i => Primrec.list_ofFn (fun j => atM Primrec.id i j))
  exact ((putList_pr (putList_pr ratCode_pr)).comp ho).of_eq
    fun M => by simp [putList,rectCode,Function.comp_def]

end Calc

end OpenLoop
end
