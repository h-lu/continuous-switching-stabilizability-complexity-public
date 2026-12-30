module

public import OpenSwitch.Proofs.DetGrowth

/-!
Compute powers, traces and successive characteristic coefficients with bounded state size.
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


variable {ι : Type} {c : ι → Bits} {n b j : ι → ℕ}
  {A B : ∀ i, IntMat (n i)} {M N : ∀ i, RatMat (n i)}

theorem matrix_product (h : MatrixTime c M) (k : MatrixTime c N) :
    MatrixTime c (n:=n) fun i => M i * N i := by
  refine MatrixTime.make h.len ?_
  intro κ d r x y hd hx hy
  have hm := h.along r hd
  have hn := k.along r hd
  simp only [Matrix.mul_apply]
  refine Works.qsumFin hm.len ?_
  intro e he ht
  exact ((hm.along Sigma.fst he).get (x:=fun z => x z.1) (y:=Sigma.snd)
    (hx.along Sigma.fst he) ht).qmul
    ((hn.along Sigma.fst he).get (x:=Sigma.snd) (y:=fun z => y z.1)
      ht (hy.along Sigma.fst he))

theorem matrix_trace (h : MatrixTime c M) :
    Works c fun i => (M i).trace := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact h.len.qsumFin fun _ hd hx => (h.along Sigma.fst hd).get (x:=Sigma.snd) (y:=Sigma.snd) hx hx

theorem identity_time (h : Works c n) :
    MatrixTime c (n:=n) fun _ => 1 := by
  refine MatrixTime.make h ?_
  intro κ d r x y hd hx hy
  exact ((hx.same hy).ite (Works.const 1) (Works.const 0)).eq fun i => by
    simp [Matrix.one_apply,Fin.ext_iff]

theorem next_coeff (A : IntMat d) (j : ℕ) :
    -((rationals (adjCoeff A j) * rationals A).trace) / ((j+1:ℕ):ℚ) = detCoeff A (j+1) := by
  rw [div_eq_iff (by positivity)]
  have ht := congrArg (fun z : ℤ => (z:ℚ)) (recurrence_trace A j)
  simpa [rationals,Matrix.trace,Matrix.mul_apply,mul_comm] using ht.symm

theorem next_row (A : IntMat d) (j : ℕ) (x y : Fin d) :
    (if x.val=y.val then (detCoeff A (j+1):ℚ) else 0) +
      (rationals (adjCoeff A j) * rationals A) x y =
    rationals (adjCoeff A (j+1)) x y := by
  rw [adjCoeff_succ]
  simp only [rationals,Matrix.mul_apply,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply]
  by_cases h : x = y <;>
    simp [h,← Fin.ext_iff]

theorem step_time (h : MatrixTime c (n:=n) fun i => rationals (A i))
    (hj : Works c j) (k : Works c fun i => state (A i) (j i)) :
    Works c fun i => state (A i) (j i + 1) := by
  have ha : MatrixTime c (n:=n) (fun i => rationals (adjCoeff (A i) (j i))) := k.snd
  have hu := matrix_product ha h
  have he := ((matrix_trace hu).qneg.qdiv (Works.natRat hj.succ.bin)).eq fun i => next_coeff (A i) (j i)
  refine he.pair (MatrixTime.rows (M:=fun i => rationals (adjCoeff (A i) (j i+1)))
    (MatrixTime.make h.len ?_))
  intro κ d r x y hd hx hy
  exact (((hx.same hy).ite (he.along r hd) (Works.const 0)).qadd
    ((hu.along r hd).get (x:=x) (y:=y) hx hy)).eq fun i => next_row .. 

theorem state_size (h : Works c n) (t : Works c b) :
    Small (fun i => (c i).length) (fun i => stateWeight (n i) (b i)) := by
  have u := ((((h.succ.add h).add t).mul h).succ)
  have z := ((Works.const 2).mul ((Works.const 3).add u)).add (Works.const 2)
  have first := ((Works.const 2).mul z).succ
  exact (first.add (h.mul (((Works.const 2).mul (h.mul first)).succ))).bound

theorem compute_state (h : MatrixTime c (n:=n) fun i => rationals (A i)) (t : Works c b)
    (he : ∀ i x y, (A i x y).natAbs ≤ 2 ^ b i) :
    Works c fun i => state (A i) (n i) := by
  refine Works.iterate (fun i j => state (A i) j) h.len ?_ (state_size h.len t)
    (fun i j hj => weight_state (he i) hj) ?_
  · refine ((Works.const (1:ℚ)).pair (identity_time h.len).rows).eq fun i => ?_
    have hu : rationals (1 : IntMat (n i)) = 1 := by
      ext x y; by_cases hh : x = y <;> simp [rationals,Matrix.one_apply,hh]
    simp [state,hu]
  · intro d hd hj hk
    exact step_time (ι:=Stage n) (c:=d) (j:=fun z => z.2.val) (n:=fun z => n z.1) (A:=fun z => A z.1) (h.along Sigma.fst hd) hj hk

end Decision
end OpenLoop
end
