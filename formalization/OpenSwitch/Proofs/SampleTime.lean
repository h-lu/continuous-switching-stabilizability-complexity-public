module

public import OpenSwitch.Proofs.OpenSearch
public import OpenSwitch.Proofs.SparseTime

/-!
Compute projection parameters, derivative tests, dyadic queues and rational trials in
polynomial time.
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


variable {ι κ : Type} {c : ι → Bits} {b a j : ι → ℕ} {f : ι → ℝ → ℝ}
  {x t : ι → ℚ}

theorem dist_time (hb : Works c b) : Works c fun i => distBound (b i) :=
  resDegree_time hb hb
theorem proj_time (hb : Works c b) : Works c fun i => projBound (b i) :=
  (dist_time hb).succ.mul (dist_time hb)
theorem mesh_time (hj : Works c j) : Works c fun i => mesh (j i) :=
  power_time (Works.const _) hj

theorem Evaluates.distance (hf : Evaluates c f) (ha : Works c a) :
    Evaluates c fun i => distanceTest (a i) (f i) := by
  intro κ d r t hd ht
  refine Known.eliminate (G:=fun i x => f (r i) (x+t i)) (ha.along r hd) (hf.along r hd) ?_
  intro ρ e s y he hy
  exact hf (r ∘ s) _ (he.trans (hd.sub s)) (hy.add (ht.along s he))

theorem total_time (hb : Works c b) (hf : Evaluates c f) :
    Works c fun i => totalBits (b i) (takeCoeff (b i) (f i)) := by
  refine hb.succ.sumFin ?_
  intro d hd hj
  exact (Known.take (hb.along Sigma.fst hd) hj (hf.along Sigma.fst hd)).real_size

theorem resolution_time (hb : Works c b) (ha : Works c a) (hf : Evaluates c f) :
    Works c fun i => resolution (b i) (a i) (f i) := by
  have hu := dist_time hb
  have hw := total_time (f:=fun i => distanceTest (a i) (f i)) hu (hf.distance ha)
  exact (((hw.add hw).add hu).add (Works.const 2))

theorem jet_time (hb : Works c b) (hf : Evaluates c f) (hj : Works c j)
    {r : ι → ℝ} (hr : Known c r) : Known c fun i => jet (b i) (f i) (r i) (j i) := by
  refine Known.take (F:=fun i t => f i (t+r i)) hb hj ?_
  intro κ d u w hd hw
  exact hf u _ hd (hw.add (hr.along u hd))

theorem cross_time {u v : ι → ℝ} (hu : Known c u) (hv : Known c v) :
    Tests c fun i => crosses (u i) (v i) :=
  (hu.same hv).not.and (((hu.le Known.zero).and (Known.zero.le hv)).or
    ((hv.le Known.zero).and (Known.zero.le hu)))

theorem suspect_time (hb : Works c b) (hf : Evaluates c f) (hx : Works c x)
    (ht : Works c t) : Tests c fun i => suspect (b i) (f i) (x i) (t i) := by
  refine Tests.anyFin hb.succ ?_
  intro d hd hj
  have hu {r} (hr : Known d r) := jet_time (f:=fun z => f z.1) (hb.along Sigma.fst hd) (hf.along Sigma.fst hd) hj hr
  have hw := Known.rat (hx.along Sigma.fst hd)
  exact cross_time (hu hw) (hu (hw.add (Known.rat (ht.along Sigma.fst hd))))

theorem halves_time (hb : Works c b) (hf : Evaluates c f) (ht : Works c t)
    (hx : Works c x) : Works c fun i => halves (b i) (f i) (t i) (x i) := by
  have hh := (suspect_time hb hf (hx.qadd ht) ht).ite (hx.qadd ht).singleton (Works.const [])
  refine ((suspect_time hb hf hx ht).ite (hx.cons hh) hh).eq fun i => ?_
  simp only [halves,List.filter_cons,decide_eq_true_eq,List.filter_nil]

theorem queueSize_time (hb : Works c b) (hj : Works c j) :
    Works c fun i => queueSize (b i) (j i) := by
  have hu := (Works.const 1).add (hj.mul (((Works.const 1).add
    (hj.mul (Works.const (bitHeight (1/2))))).add (Works.const 1)))
  exact ((Works.const 1).add ((Works.const 2).mul (hb.succ.mul hb))).mul
    (((Works.const 2).mul ((Works.const 7).add ((Works.const 3).mul hu))).add (Works.const 1))

theorem expand_time (hb : Works c b) (hf : Evaluates c f) (ht : Works c t)
    {l : ι → List ℚ} (hl : Works c l) :
    Works c fun i => (l i).flatMap (halves (b i) (f i) (t i)) := by
  refine hl.flatMap (fun i => halves (b i) (f i) (t i)) ?_
  intro e he hx
  have hbase : Evaluates e fun z => f z.1 := hf.along Sigma.fst he
  have ha := halves_time (f:=fun z => f z.1) (hb.along Sigma.fst he) hbase (ht.along Sigma.fst he) hx
  exact ha

theorem queue_time (hb : Works c b) (hf : Evaluates c f) (hj : Works c j)
    (hl : ∀ i, Line (b i) (f i)) : Works c fun i => queue (b i) (f i) (j i) := by
  refine Works.iterate (fun i => queue (b i) (f i)) hj (by simp only [queue]; exact Works.const [0])
    (queueSize_time hb hj).bound (fun i _ h => queue_size (hl i) h) ?_
  intro d hd hw hq
  have ht := mesh_time hw.succ
  simp only [queue]
  have hbase : Evaluates d fun z => f z.1 := hf.along Sigma.fst hd
  have ha := expand_time (f:=fun z => f z.1) (hb.along Sigma.fst hd) hbase ht hq
  exact ha

theorem trials_time (hb : Works c b) (ha : Works c a) (hf : Evaluates c f)
    (hl : ∀ i, Line (b i) (f i)) : Works c fun i => trials (b i) (a i) (f i) := by
  have hj := resolution_time (f:=f) hb ha hf
  refine (queue_time (f:=f) hb hf hj hl).map _ ?_
  intro d hd hx
  exact hx.qadd ((Works.const 2).qmul ((mesh_time hj).along Sigma.fst hd))

end Decision
end OpenLoop
end
