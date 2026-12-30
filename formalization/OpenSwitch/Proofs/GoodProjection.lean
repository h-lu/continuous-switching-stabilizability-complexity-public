module

public import OpenSwitch.Proofs.DistanceRoots

/-!
Select the maximal fiber degree and a first nonvanishing coefficient of the root-difference
test.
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


open Polynomial

structure Good (b a k : ℕ) (F : Vec (n+1) → ℝ) : Prop where
  pos : 0 < a
  le : a ≤ b
  coeff : k ≤ distBound b
  bound : ∀ y, Line a (fiber F y)
  low : ∀ j, j < k → ∀ y, project b a j F y = 0
  some : ∃ y, project b a k F y ≠ 0

variable {F : Vec (n+1) → ℝ}
theorem nonconstant_fiber {y : Vec n} {x : ℝ} (h : Regular d F)
    (hx : fiber F y x ≠ 0) : 0 < (interpolate (d+2) (fiber F y)).natDegree := by
  have he := (h.fiberLine y).interpolated.2.1
  by_contra! hh
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hh)] at he
  apply hx
  simpa [← he x,eval_C] using he 0

theorem good_exists (h : Regular d F) (hn : (domainOf F).Nonempty) :
    ∃ a k, Good (d+2) a k F := by
  obtain ⟨u,hu⟩ := hn
  have hu' : liftPoint (u 0) (Fin.tail u) ∈ domainOf F := by
    rw [liftPoint,Fin.cons_self_tail]; exact hu
  let p := fun y => interpolate (d+2) (fiber F y)
  have hp : ∀ y, (p y).natDegree ≤ d+2 := fun y => (h.fiberLine y).interpolated.1
  have he : ∀ y x, (p y).eval x = fiber F y x := fun y => (h.fiberLine y).interpolated.2.1
  let A := fun j => ∃ y, (p y).natDegree = j
  let a := Nat.findGreatest A (d+2)
  have ha : a ≤ d+2 := Nat.findGreatest_le _
  have hall : ∀ y, (p y).natDegree ≤ a := fun y => Nat.le_findGreatest (P:=A) (hp y) ⟨y,rfl⟩
  have hpos := lt_of_lt_of_le (nonconstant_fiber h (fiber_ne hu')) (hall (Fin.tail u))
  obtain ⟨y,hy⟩ : A a := Nat.findGreatest_spec (P:=A) (hp (Fin.tail u)) ⟨_,rfl⟩
  have hpy : p y ≠ 0 := fun e => by rw [e,natDegree_zero] at hy; omega
  obtain ⟨t,ht⟩ := distance_some hpy (he y)
  rw [hy] at ht
  let q := interpolate (distBound (d+2)) (distanceTest a (fiber F y))
  obtain ⟨hq,eq,ec⟩ := ((h.fiberLine y).distance ha).interpolated
  have hnq : q ≠ 0 := by
    intro e
    apply ht
    rw [← eq]
    change q.eval t = 0
    rw [e,eval_zero]
  let K := fun k => ∃ z, project (d+2) a k F z ≠ 0
  have hk : K q.natDegree := ⟨y,by
    rw [project,ec]
    exact leadingCoeff_ne_zero.mpr hnq⟩
  have hK : ∃ k, K k := ⟨_,hk⟩
  exact ⟨a,Nat.find hK,hpos,ha,(Nat.find_min' hK hk).trans hq,
    fun z => ⟨_,hall z,he z⟩,fun j hj z => by_contra fun e => Nat.find_min hK hj ⟨z,e⟩,
    Nat.find_spec hK⟩

end Decision
end OpenLoop
end
