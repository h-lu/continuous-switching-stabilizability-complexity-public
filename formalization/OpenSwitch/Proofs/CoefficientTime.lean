module

public import OpenSwitch.Proofs.KnownReal

/-!
Compute individual polynomial coefficients from exact evaluations on a grid using determinants.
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


variable {ι κ : Type} {c : ι → Bits} {u v j : ι → ℕ} {F : ι → ℝ → ℝ}

theorem Known.det {M : ∀ i, Mat (u i)} (h : Works c u)
    (k : ∀ {κ : Type} {d : κ → Bits} (r : κ → ι) (x y : ∀ i, Fin (u (r i))),
      Fast d (fun i => c (r i)) → Works d (fun i => (x i).val) → Works d (fun i => (y i).val) →
      Known d (fun i => M (r i) (x i) (y i))) :
    Known c fun i => (M i).det := by
  have hh : MatrixTime c (n:=u) fun i => (M i).map rational :=
    MatrixTime.make h fun r x y hd hx hy => (k r x y hd hx hy).work
  refine ⟨_,determinant hh,fun i => ?_⟩
  rw [Rat.cast_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro x y
  let a := fun z : (Σ i, Fin (u i) × Fin (u i)) => (Blob.mk (c z.1),z.2.1.val,z.2.2.val)
  have ha : Works (fun z => write (a z)) a := Fast.self _
  have he := k (d:=fun z => write (a z)) Sigma.fst (fun z => z.2.1) (fun z => z.2.2)
    ha.fst.fast ha.snd.fst ha.snd.snd
  exact he.cast ⟨i,x,y⟩

theorem Known.grid (h : Works c u) : Known c fun i => (Decision.grid (u i)).det := by
  refine Known.det h.succ ?_
  intro κ d r x y hd hx hy
  exact (Known.nat hx).pow hy

theorem Known.take (h : Works c u) (k : Works c j)
    (f : ∀ {κ : Type} {d : κ → Bits} (r : κ → ι) (x : κ → ℝ),
      Fast d (fun i => c (r i)) → Known d x → Known d (fun i => F (r i) (x i))) :
    Known c fun i => takeCoeff (u i) (F i) (j i) := by
  unfold takeCoeff
  refine Known.ite (k.le h) (Known.div ?_ (Known.grid h)) Known.zero
  refine Known.det (M:=fun i => replaceGrid (u i) (j i) (F i)) h.succ ?_
  intro κ d r x y hd hx hy
  exact Known.ite (hy.same (k.along r hd)) (f r _ hd (Known.nat hx)) ((Known.nat hx).pow hy)

end Decision
end OpenLoop
end
