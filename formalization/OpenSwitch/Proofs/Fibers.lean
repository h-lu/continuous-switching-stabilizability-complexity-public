module

public import OpenSwitch.Proofs.OpenWeights

/-!
Adjoin both endpoints to each vertical fiber and bound the degrees of the projected
coefficients.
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

def liftPoint (x : ℝ) (y : Vec n) : Vec (n+1) := Fin.cons x y
@[simp] theorem lift_zero (x : ℝ) (y : Vec n) : liftPoint x y 0 = x := Fin.cons_zero _ _
@[simp] theorem lift_succ (x : ℝ) (y : Vec n) (i : Fin n) :
    liftPoint x y i.succ = y i := Fin.cons_succ .. 

theorem lift_continuous {X : Type} [TopologicalSpace X] {x : X → ℝ} {y : X → Vec n}
    (hx : Continuous x) (hy : Continuous y) : Continuous fun z => liftPoint (x z) (y z) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa using hx
  | succ i => simp only [lift_succ]; exact (continuous_apply i).comp hy

theorem box_lift {x : ℝ} {y : Vec n} : box (liftPoint x y) ↔ x ∈ Ioo 0 1 ∧ box y := by
  simp only [box,Fin.forall_fin_succ,lift_zero,lift_succ,mem_Ioo]

def fiber (F : Vec (n+1) → ℝ) (y : Vec n) (x : ℝ) :=
  x * (1-x) * F (liftPoint x y)
def distanceTest (a : ℕ) (f : ℝ → ℝ) (t : ℝ) := eliminant a f (fun x => f (x+t))
def distBound (d : ℕ) := resDegree d d
def projBound (d : ℕ) := (distBound d + 1) * distBound d
def project (d a k : ℕ) (F : Vec (n+1) → ℝ) (y : Vec n) :=
  takeCoeff (distBound d) (distanceTest a (fiber F y)) k

variable {F : Vec (n+1) → ℝ} {a : ℕ}
@[simp] theorem fiber_zero (F : Vec (n+1) → ℝ) (y : Vec n) : fiber F y 0 = 0 := by simp [fiber]
@[simp] theorem fiber_one (F : Vec (n+1) → ℝ) (y : Vec n) : fiber F y 1 = 0 := by simp [fiber]
theorem fiber_ne {x : ℝ} {y : Vec n} (h : liftPoint x y ∈ domainOf F) :
    fiber F y x ≠ 0 := by
  have he := (box_lift.mp h.1).1
  exact mul_ne_zero (mul_ne_zero he.1.ne' (sub_pos.mpr he.2).ne') h.2

theorem Regular.fiberLine (h : Regular d F) (y : Vec n) : Line (d+2) (fiber F y) := by
  have he := h.2 (liftPoint 0 y) (liftPoint 1 0)
  have hg : Line d fun t => F (liftPoint t y) := by
    apply he.eq
    intro t; congr 1; ext i
    cases i using Fin.cases <;> simp
  rw [Nat.add_comm]
  exact (Line.id.mul ((Line.const 1).sub Line.id)).mul hg

theorem Regular.fiberFix (h : Regular d F) (t : ℝ) :
    Regular (d+2) (fun y => fiber F y t) := by
  have hh : Regular d fun y => F (liftPoint t y) := by
    refine ⟨h.1.comp (lift_continuous continuous_const continuous_id),?_⟩
    intro x v
    apply (h.2 (liftPoint t x) (liftPoint 0 v)).eq
    intro s; congr 1; ext i
    cases i using Fin.cases <;> simp
  exact ((hh.scale (t*(1-t))).weaken (by omega)).eq fun y => mul_comm ..

theorem resDegree_mono (h : a ≤ d) : resDegree a d ≤ distBound d :=
  Nat.mul_le_mul (Nat.add_le_add h h) (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))

theorem Line.translate {f : ℝ → ℝ} (h : Line d f) (r : ℝ) : Line d fun t => f (r+t) := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨taylor r p,by simpa only [natDegree_taylor],?_⟩
  intro x; simp [taylor_apply,he,add_comm]

theorem Line.distance {f : ℝ → ℝ} (h : Line d f) (ha : a ≤ d) :
    Line (distBound d) (distanceTest a f) :=
  (Line.eliminate (F:=fun _ => f) (G:=fun t x => f (x+t)) (fun _ => Line.const _) h.translate a).weaken
    (resDegree_mono ha)

theorem Regular.distanceFix (h : Regular d F) (ha : a ≤ d+2) (t : ℝ) :
    Regular (distBound (d+2)) (fun y => distanceTest a (fiber F y) t) :=
  (Regular.eliminate (F:=fiber F) (G:=fun y x => fiber F y (x+t))
    h.fiberFix (fun _ => h.fiberFix _) a).weaken (resDegree_mono ha)

theorem Regular.projected (h : Regular d F) (ha : a ≤ d+2) (k : ℕ) :
    Regular (projBound (d+2)) (project (d+2) a k F) :=
  Regular.take (F:=fun y => distanceTest a (fiber F y)) (h.distanceFix ha) _ _

end Decision
end OpenLoop
end
