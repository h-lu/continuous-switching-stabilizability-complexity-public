module

public import OpenSwitch.Proofs.SignLift

/-!
Compute the rational lift and decide strict positivity of all off-diagonal entries.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Calc
open Primrec

variable {α : Type} [Primcodable α]

theorem finitePred {ι : Type} [Fintype ι] {p : α → ι → Prop}
    (h : ∀ i, PrimrecPred fun t => p t i) : PrimrecPred (fun t => ∀ i, p t i) := by
  suffices ∀ s : Finset ι, PrimrecPred fun t => ∀ i ∈ s, p t i by
    simpa only [Finset.mem_univ,forall_const] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact (Primrec.eq.comp (const (α := α) 0) (const 0)).of_eq fun _ => by simp
  | @insert i s hi ih =>
    exact ((h i).and ih).of_eq fun t => (Finset.forall_mem_insert i s _).symm

theorem strict_pr : PrimrecPred fun M : RatMat d => StrictMetzler (realMat M) := by
  apply finitePred; intro i
  apply finitePred; intro j
  refine ((Primrec.eq.comp (const i) (const j)).or
    (rat_lt.comp (const (0:ℚ)) (atM Primrec.id i j))).of_eq ?_
  intro M; simp [realMat,or_iff_not_imp_left]

theorem liftVec {η : α → ℚ} {v : α → QVec d} (he : Primrec η) (hv : Primrec v) :
    Primrec fun t => liftedVector (η t) (v t) := by
  apply fn; intro i
  cases i using Fin.cases with
  | zero => exact const _
  | succ i => exact rat_mul.comp he (atFn hv i)

theorem aux {a : α → ℚ} {P : α → RatMat d} (ha : Primrec a) (hp : Primrec P) :
    Primrec fun t => auxiliary (a t) (P t) := by
  apply mat; intro i j
  cases i using Fin.cases with
  | zero => exact const _
  | succ i =>
    cases j using Fin.cases with
    | zero => exact const _
    | succ j => exact rat_sub.comp (atM hp i j) (rat_mul.comp ha (const _))

theorem phys {P : α → RatMat (d+1)} (hp : Primrec P) :
    Primrec fun t => physical (P t) :=
  mm (mm (const _) hp) (const _)

theorem lift_pr {P : α → Table m d} {v g : α → QVec d} {a : α → ℕ} {η : α → ℚ}
    (hp : Primrec P) (ha : Primrec a) (he : Primrec η) (hv : Primrec v) (hg : Primrec g) :
    Primrec fun t => liftTable (P t) (a t) (η t) (v t) (g t) := by
  apply fn; intro i
  cases i using Fin.lastCases with
  | cast i =>
    simp only [liftTable,append_cast]
    exact phys (aux (rat_natCast.comp ha) (atFn hp i))
  | last =>
    simp only [liftTable,append_last]
    have hu := liftVec he hv
    have hf := liftVec he hg
    exact phys (mat fun i j => rat_sub.comp
      (rat_mul.comp (atFn hu i) (atFn hf j)) (const _))

theorem effective_of_comp {T : ℕ → Table m d} (h : Computable T) : EffectiveTable T :=
  effective_of_entries fun i j k => (atM (atFn Primrec.id i) j k).to_comp.comp h

theorem comp_fn {β : Type} [Primcodable β] [Inhabited β] {f : α → Fin n → β}
    (h : ∀ i, Computable fun t => f t i) : Computable f := by
  have hs : Primrec (fun l : List β => fun i : Fin n => l.getD i.val default) :=
    fn fun i => (list_getD _).comp Primrec.id (const i.val)
  exact (hs.to_comp.comp (comp_ofFn h)).of_eq fun t => by funext i; exact getD_ofFn _ _ _

end Calc

end OpenLoop
end
