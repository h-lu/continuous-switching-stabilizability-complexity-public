module

public import OpenSwitch.Proofs.ReturnNetwork

/-!
Enumerate the fixed-length routes and evaluate their coefficients within a polynomial bit
budget.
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


variable {ι : Type} {c : ι → Bits}
  {u v j : ι → ℕ} {l : ι → List ℕ} {A : ι → Term ℕ} {P : ι → SumR ℕ}
  {m : ι → ℕ} {q : ∀ i, Fin (m i ^ 11)}

theorem pow_time (h : Works c u) (k : Works c v) (b : ℕ) (e : ∀ i, v i ≤ b) :
    Works c fun i => u i ^ v i := by
  induction b generalizing v with
  | zero => simpa [show v = fun _ => 0 by exact funext fun i => Nat.eq_zero_of_le_zero (e i)]
      using (Works.const (c:=c) (1:ℕ))
  | succ b ih =>
    have hk := ih k.pred fun i => by have := e i; omega
    refine (k.isZero.ite (Works.const 1) (hk.mul h)).eq fun i => ?_
    cases h : v i <;> simp [pow_succ]

def routeOf (m : ℕ) (q : Fin (m ^ 11)) : Route m :=
  (finFunctionFinEquiv (m:=m) (n:=11)).symm q

theorem route_time {r : ι → Fin 11} (h : Works c m)
    (k : Works c (fun i => (q i).val)) (g : Works c (fun i => (r i).val)) :
    Works c fun i => (routeOf (m i) (q i) (r i)).val :=
  (k.div (pow_time h g 11 (fun i => (r i).isLt.le))).mod h

theorem pick_time (h : Works c u) (k : Works c j) :
    Works c fun i => selector (u i) (j i) := by
  have hx := (Works.const 2).mul h
  exact ((k.same hx.succ).ite (Works.const 1) (Works.const 0)).qsub
    ((k.same (hx.add (Works.const 2))).ite (Works.const 1) (Works.const 0))

theorem slot_time (h : Works c l) (k : Works c v) (t : Works c j) :
    Works c fun i => slot (l i) (v i) (j i) :=
  (k.lt h.length).ite (pick_time (h.getD k (Works.const 0)) t)
    (t.isZero.ite (Works.const 1) (Works.const 0))

theorem contribution_time (h : Works c m) (k : Works c (fun i => (q i).val))
    (t : Works c A) : Works c fun i => contribution (A i) (routeOf (m i) (q i)) := by
  unfold contribution
  refine t.fst.integerRat.qmul ((Works.const 11).qprodFin (F:=fun (i:ι) (r:Fin 11) => slot (A i).2 r (routeOf (m i) (q i) r)) ?_)
  intro d hd hr
  exact slot_time (t.snd.along Sigma.fst hd) hr
    (route_time (ι:=Stage (fun _ : ι => 11)) (c:=d) (m:=fun z => m z.1) (q:=fun z => q z.1) (r:=fun z => z.2)
      (h.along Sigma.fst hd) (k.along Sigma.fst hd) hr)

theorem divisor_time (h : Works c P) : Works c fun i => divisor (P i) := by
  have ht := h.map (fun _ a => (a.1.natAbs:ℚ)) fun _ _ ha => Works.natRat ha.fst.mag
  refine (ht.qsum.qadd (Works.const 1)).eq fun i => ?_
  simp [divisor,magnitude,Function.comp_def]

theorem coeff_time (h : Works c m) (k : Works c (fun i => (q i).val)) (t : Works c P) :
    Works c fun i => coeff (P i) (routeOf (m i) (q i)) := by
  have hh := t.map (fun i a => contribution a (routeOf (m i) (q i)))
    fun d hd ha => contribution_time (ι:=Stage (fun i => (P i).length)) (c:=d) (A:=fun z => (P z.1).get z.2) (m:=fun z => m z.1) (q:=fun z => q z.1)
      (h.along Sigma.fst hd) (k.along Sigma.fst hd) ha
  exact (Works.const 1).qadd (hh.qsum.qdiv (divisor_time t))

end StrictReal
end OpenLoop
end
