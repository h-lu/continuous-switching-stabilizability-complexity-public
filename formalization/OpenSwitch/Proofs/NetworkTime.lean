module

public import OpenSwitch.Proofs.TensorTime

/-!
Compute the entries of the rational cycle construction with polynomial bit complexity.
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


variable {ι : Type} {c : ι → Bits} {m : ι → ℕ} {P : ι → SumR ℕ}
  {y z : ∀ i, Fin (order (m i))} {a : ∀ i, Fin (m i)}

theorem parts (hm : ∀ i, 0 < m i) (h : Works c fun i => (y i).val) :
    ∃ (q : ∀ i, Fin (m i ^ 11)) (k : ι → Fin 11),
      Works c (fun i => (q i).val) ∧ Works c (fun i => (k i).val) ∧
      ∀ i, index (m i) (y i) = if (y i).val = 0 then none else some (routeOf (m i) (q i),k i) := by
  let r (i : ι) : Fin (m i ^ 11 * 11) := ⟨(y i).val-1,by
    have he : (y i).val < m i ^ 11 * 11 + 1 := (y i).isLt
    have hp : 0 < m i ^ 11 * 11 := by have := hm i; positivity
    omega⟩
  refine ⟨fun i => (finProdFinEquiv.symm (r i)).1,fun i => (finProdFinEquiv.symm (r i)).2,
    h.pred.div (Works.const 11),h.pred.mod (Works.const 11),fun i => ?_⟩
  have hh : (r i).val = (y i).val-1 := rfl
  generalize y i = t at hh ⊢
  unfold index
  unfold order at t ⊢
  rw [Equiv.trans_apply]
  cases t using Fin.cases with
  | zero => simp
  | succ j =>
    have ht : r i = j := Fin.ext (by simpa using hh)
    dsimp only
    rw [ht]
    simp only [finSuccEquiv_succ,Fin.val_succ,Nat.succ_ne_zero,ite_false]
    rfl

theorem network_time (h : Works c m) (hm : ∀ i, 0 < m i) (t : Works c P) :
    TableTime c (m:=m) (d:=fun i => order (m i)) (fun i => network (m i) (P i)) := by
  refine TableTime.make h (((h.pow 11).mul (Works.const 11)).succ) ?_
  intro κ e r a y z he ha hy hz
  let n := fun i => m (r i)
  have hn := h.along r he
  obtain ⟨q,k,hq,hk,eq⟩ := parts (ι:=κ) (m:=n) (y:=y) (fun i => hm _) hy
  obtain ⟨b,j,hb,hj,eb⟩ := parts (ι:=κ) (m:=n) (y:=z) (fun i => hm _) hz
  have hc := coeff_time (ι:=κ) (m:=n) (q:=q) hn hq (t.along r he)
  have hv := route_time (ι:=κ) (m:=n) (q:=b) (r:=j) hn hb hj
  have hp := (hv.same ha).ite (Works.const (1:ℚ)) (Works.const 0)
  have hf := (hj.same (Works.const 10)).ite hp (Works.const 0)
  have hg := ((hq.same hb).and (hk.same hj.succ)).ite hp (Works.const 0)
  have hh := hk.isZero.ite hc (Works.const 0)
  have ht := hy.isZero.ite (hz.isZero.ite (Works.const 0) hf) (hz.isZero.ite hh hg)
  have hd := (hy.same hz).ite (Works.const (1:ℚ)) (Works.const 0)
  refine (ht.qsub hd).eq fun i => ?_
  have hu : routeOf (n i) (q i) = routeOf (n i) (b i) ↔ (q i).val = (b i).val :=
    (Equiv.apply_eq_iff_eq _).trans Fin.ext_iff
  have hw : routeOf (n i) (b i) (j i) = a i ↔
      (routeOf (n i) (b i) (j i)).val = (a i).val := Fin.ext_iff
  simp only [network,Matrix.sub_apply,mat,Matrix.of_apply,Matrix.one_apply]
  rw [eq i,eb i]
  by_cases uy : (y i).val = 0 <;> by_cases uz : (z i).val = 0 <;>
    simp only [uy,uz,ite_true,ite_false,edge,pulse,hu,hw,Fin.ext_iff]

end StrictReal
end OpenLoop
end
