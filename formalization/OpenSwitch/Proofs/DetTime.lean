module

public import OpenSwitch.Proofs.DetIteration

/-!
A polynomial-time determinant algorithm for integer matrices and rational matrices with cleared
denominators.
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


variable {ι : Type} {c : ι → Bits} {n b : ι → ℕ}
  {A : ∀ i, IntMat (n i)} {M : ∀ i, RatMat (n i)} {x : ι → ℚ}

theorem power_time (h : Works c x) (k : Works c n) :
    Works c fun i => x i ^ n i :=
  (k.replicate h).qprod.eq fun _ => List.prod_replicate ..

theorem determinant_integer (h : MatrixTime c (n:=n) fun i => rationals (A i))
    (t : Works c b) (he : ∀ i j k, (A i j k).natAbs ≤ 2 ^ b i) :
    Works c fun i => ((A i).det : ℚ) := by
  have ht := (compute_state (A:=A) h t he).fst
  refine ((power_time (Works.const (-1:ℚ)) h.len).qmul ht).eq fun i => ?_
  rw [det_from_rev]
  simp [state]

theorem denominator_time (h : MatrixTime c M) :
    Works c fun i => (denominator (M i):ℚ) := by
  simp only [denominator,Nat.cast_prod]
  refine h.len.qprodFin ?_
  intro d hd hj
  have hh := h.along Sigma.fst hd
  refine hh.len.qprodFin ?_
  intro e he hk
  exact Works.natRat ((hh.along Sigma.fst he).get (x:=fun z => z.1.2) (y:=Sigma.snd)
    (hj.along Sigma.fst he) hk).den

def whole (M : RatMat d) := M.map (integerize (denominator M))
theorem cast_whole (M : RatMat d) :
    rationals (whole M) = (denominator M:ℚ) • M := by
  ext i j
  change (integerize (denominator M) (M i j):ℚ) = denominator M * M i j
  exact_mod_cast integerize_cast (den_dvd M i j)

theorem whole_time (h : MatrixTime c M) :
    MatrixTime c (n:=n) fun i => rationals (whole (M i)) := by
  refine MatrixTime.make h.len ?_
  intro κ e r j k he hj hk
  have hu := h.along r he
  refine ((denominator_time hu).qmul (hu.get (x:=j) (y:=k) hj hk)).eq fun i => ?_
  rw [cast_whole]
  rfl

theorem det_whole (M : RatMat d) :
    ((Matrix.det (whole M) : ℤ) : ℚ) / (denominator M:ℚ)^d = M.det := by
  have he : ((Matrix.det (whole M) : ℤ) : ℚ) = (rationals (whole M)).det := Int.cast_det _
  rw [he,cast_whole,Matrix.det_smul,Fintype.card_fin,mul_div_cancel_left₀]
  exact pow_ne_zero _ (by exact_mod_cast (denom_pos M).ne')

theorem determinant (h : MatrixTime c M) : Works c fun i => (M i).det := by
  have ht := h.rows.wt
  have hu := ht.add ((ht.mul h.len).mul h.len)
  have hd := determinant_integer (A:=fun i => whole (M i)) (whole_time h) hu
    (fun i j k => integerize_le (M i) j k)
  exact (hd.qdiv (power_time (denominator_time h) h.len)).eq fun i => det_whole _

end Decision
end OpenLoop
end
