module

public import OpenSwitch.Proofs.SearchTime

/-!
Evaluate the stability polynomials and search for an open set of successful weights for fixed
mode count.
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


variable {ι : Type} {c : ι → Bits}
  {b : ι → ℕ} {L : ∀ i, Table m (b i)} {p : ι → Vec m}

theorem Known.fixed_sum {f : ι → Fin m → ℝ} (hf : ∀ j, Known c fun i => f i j) :
    Known c fun i => ∑ j, f i j := by
  induction m with
  | zero => simp only [Finset.univ_eq_empty,Finset.sum_empty]; exact Known.zero
  | succ m ih =>
    simp only [Fin.sum_univ_succ]
    exact (hf 0).add (ih (f:=fun i j => f i j.succ) fun j => hf _)

theorem mix_time (h : TableTime c (m:=fun _ => m) L) (hp : PointTime c p)
    {x y : ∀ i, Fin (b i)} (hx : Works c fun i => (x i).val) (hy : Works c fun i => (y i).val) :
    Known c fun i => mix (realize (L i)) (p i) (x i) (y i) := by
  simp only [mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Known.fixed_sum
  intro j
  exact (hp j).mul (Known.rat (h.cell (a:=fun _ => j) (b:=x) (e:=y) (Works.const _) hx hy))

theorem char_time (h : TableTime c (m:=fun _ => m) L) (hp : PointTime c p) :
    Evaluates c fun i => characteristic (mix (realize (L i)) (p i)) := by
  intro κ d r t hd ht
  have hm := h.along r hd
  have hw := hp.along r hd
  refine Known.det (M:=fun i => Matrix.scalar (Fin (b (r i))) (t i) -
    mix (realize (L (r i))) (p (r i))) hm.dim ?_
  intro ρ e s x y he hx hy
  simp only [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply]
  exact (Known.ite (hx.finEq (x:=x) (y:=y) hy) (ht.along s he) Known.zero).sub
    (mix_time (hm.along s he) (hw.along s he) (x:=x) (y:=y) hx hy)

theorem sum_test_time (h : TableTime c (m:=fun _ => m) L) (hp : PointTime c p) :
    Evaluates c fun i => sumTest (mix (realize (L i)) (p i)) := by
  intro κ d r t hd ht
  have hc : Evaluates d (fun i => characteristic (mix (realize (L (r i))) (p (r i)))) :=
    char_time (h.along r hd) (hp.along r hd)
  refine Known.eliminate (h.dim.along r hd) hc ?_
  intro ρ e s x he hx
  exact hc s _ he ((ht.along s he).sub hx)

theorem hur_test_time (h : TableTime c (m:=fun _ => m) L) (hp : PointTime c p)
    {j : ι → ℕ} (hj : Works c j) :
    Known c fun i => hurTest (mix (realize (L i)) (p i)) (j i) := by
  simp only [hurTest,sq]
  exact Known.take (h.dim.mul h.dim) hj (sum_test_time h hp)

theorem degree_time (h : Works c b) : Works c fun i => ((b i)^2+1)*measureDeg (b i) := by
  simp only [measureDeg,sq]
  have hh := (h.mul h).succ
  exact hh.mul (hh.mul (resDegree_time h h))

theorem coefficient_count (h : Works c b) : Works c fun i => (b i)^2 + 1 := by
  simpa only [sq] using (h.mul h).succ

theorem frontier_time (h : TableTime c (m:=fun _ => m) L) :
    FamilyTime c fun i => frontierPoly (realize (L i)) := by
  intro κ d r p hd hp
  have ht := h.along r hd
  simp only [frontierPoly]
  refine Known.prod (coefficient_count ht.dim) ?_
  intro e he hj
  exact hur_test_time (ht.along Sigma.fst he) (hp.along Sigma.fst he) hj

theorem stable_time (h : TableTime c (m:=fun _ => m) L) :
    RegionTime c fun i => stableSet (realize (L i)) := by
  intro κ d r p hd hp
  have ht := h.along r hd
  simp only [stableSet,mem_ofPred_eq,stable_iff]
  refine hp.in_box.and (Tests.allFin (coefficient_count ht.dim) ?_)
  intro e he hj
  exact Known.zero.lt (hur_test_time (ht.along Sigma.fst he) (hp.along Sigma.fst he) hj)

theorem static_time (h : TableTime c (m:=fun _ => m) L) (hm : 0 < m) :
    Tests c fun i => Static (realize (L i)) := by
  have hu := feasibility (F:=fun i => frontierPoly (realize (L i)))
    (V:=fun i => stableSet (realize (L i))) (degree_time h.dim)
    (frontier_time h) (stable_time h) (fun i => regular_frontier _) (fun i => stable_region _)
  exact hu.iff fun i => (weights_iff hm _).symm

end Decision
end OpenLoop
end
