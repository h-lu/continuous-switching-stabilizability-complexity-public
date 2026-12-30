module

public import OpenSwitch.Proofs.LiftAlgorithm

/-!
Search effectively for parameters that make the lifted rational matrices strictly Metzler.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Lift

abbrev Input (m d : ℕ) := Table m d × QVec d × QVec d

def parameters (k : ℕ) : ℕ × ℚ :=
  (@Encodable.decode _ (inferInstance : Primcodable (ℕ × ℚ)).toEncodable k).getD (0,0)

def Ready (x : Input m d) (p : ℕ × ℚ) : Prop :=
  1 < p.1 ∧ 0 < p.2 ∧
  (∀ j, 0 < (basisChange d).mulVec (liftedVector p.2 x.2.1) j ∧
      0 < Matrix.vecMul (liftedVector p.2 x.2.2) (basisChange d)⁻¹ j) ∧
  ∀ i, StrictMetzler (realize (liftTable x.1 p.1 p.2 x.2.1 x.2.2) i)

def test (x : Input m d) (k : ℕ) := Ready x (parameters k)

theorem test_total (x : Input m d) : ∃ k, test x k := by
  obtain ⟨a,η,ha,hη,h⟩ := PolyCircuit.positive_exists x.1 x.2.1 x.2.2
  refine ⟨@Encodable.encode _ (inferInstance : Primcodable (ℕ × ℚ)).toEncodable (a,η),?_⟩
  simp only [test,parameters,Encodable.encodek,Option.getD_some]
  exact ⟨ha,hη,h.2.1,h.2.2.1⟩

def choice (x : Input m d) := parameters (Nat.find (test_total x))

theorem choice_ok (P : Table m d) (v g : QVec d) :
    let p := choice (P,v,g)
    1 < p.1 ∧ 0 < p.2 ∧ PositiveLift P p.1 p.2 v g := by
  obtain ⟨ha,hη,hv,hm⟩ := Nat.find_spec (test_total (P,v,g))
  exact ⟨ha,hη,det_ne d,hv,hm,fun w hw =>
    ⟨positive hw hv hm,gain_lift hw _ _ _ _⟩⟩

open Calc Primrec

theorem parameters_pr : Primrec parameters := option_getD.comp (Primrec.decode (α := ℕ × ℚ)) (const _)

theorem test_pr : PrimrecRel (@test m d) := by
  have hx := fst (α := Input m d) (β := ℕ)
  have hp := parameters_pr.comp (snd (α := Input m d))
  have ha := fst.comp hp
  have he := snd.comp hp
  have hv := fst.comp (snd.comp hx)
  have hg := snd.comp (snd.comp hx)
  have hu := mv (const (basisChange d)) (liftVec he hv)
  have hf := vm (liftVec he hg) (const (basisChange d)⁻¹)
  have ht := lift_pr (fst.comp hx) ha he hv hg
  exact ((nat_lt.comp (const 1) ha).and ((rat_lt.comp (const 0) he).and
    ((finitePred (fun j => (rat_lt.comp (const 0) (atFn hu j)).and
      (rat_lt.comp (const 0) (atFn hf j)))).and (finitePred (fun i =>
        strict_pr.comp (atFn ht i)))))).primrecRel

theorem choice_comp : Computable (@choice m d) :=
  parameters_pr.to_comp.comp (Computable.find (P := test)
    (PrimrecPred.computablePred test_pr) test_total)

def prepared (x : Input m d) :=
  liftTable x.1 (choice x).1 (choice x).2 x.2.1 x.2.2

set_option maxHeartbeats 800000 in
theorem prepared_comp : Computable (@prepared m d) := by
  have hx := fst (α := Input m d) (β := ℕ × ℚ)
  have ht := lift_pr (fst.comp hx) (fst.comp snd) (snd.comp snd)
    (fst.comp (snd.comp hx)) (snd.comp (snd.comp hx))
  exact (ht.to_comp.comp (Computable.id.pair (choice_comp (m := m) (d := d)))).of_eq fun _ => rfl

end Lift

end OpenLoop
end
