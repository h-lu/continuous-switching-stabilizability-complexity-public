module

public import OpenSwitch.Proofs.LanguageTime
public import OpenSwitch.Proofs.PairDecision

/-!
Implement the two-dimensional strict decision procedure on encoded rational tables.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Plane

variable {ι : Type} {c : ι → Bits} {m : ι → ℕ} {A B : ι → RatMat 2}
  {p : ι → Curve} {x : ι → ℚ} {L : ∀ i, Table (m i) 2}

theorem Tests.positiveAt (hp : Works c p) (hx : Works c x) :
    Tests c fun i => Plane.positiveAt (p i) (x i) :=
  (Works.const 0).qlt (((hp.fst.qmul (hx.qpow 2)).qadd (hp.snd.fst.qmul hx)).qadd hp.snd.snd)

theorem Tests.onSegment (hp : Works c p) (hx : Works c x) :
    Tests c fun i => Plane.onSegment (p i) (x i) :=
  (Tests.positiveAt hp (Works.const 0)).or ((Tests.positiveAt hp hx).or
    (((Works.const 0).qle hp.center).and ((hp.center.qle hx).and (Tests.positiveAt hp hp.center))))

abbrev Matrix2 (c : ι → Bits) (A : ι → RatMat 2) :=
  ∀ j k, Works c fun i => A i j k

theorem Matrix2.trace (ha : Matrix2 c A) : Works c fun i => tr (A i) := (ha 0 0).qadd (ha 1 1)
theorem Matrix2.det (ha : Matrix2 c A) (hb : Matrix2 c B) :
    Works c fun i => curveDet (A i) (B i) := by
  have h k l := (hb k l).qsub (ha k l)
  exact (((h 0 0).qmul (h 1 1)).qsub ((h 0 1).qmul (h 1 0))).pair
    ((((((ha 0 0).qmul (h 1 1)).qadd ((h 0 0).qmul (ha 1 1))).qsub
      ((ha 0 1).qmul (h 1 0))).qsub ((h 0 1).qmul (ha 1 0))).pair
    (((ha 0 0).qmul (ha 1 1)).qsub ((ha 0 1).qmul (ha 1 0))))

theorem Matrix2.good (ha : Matrix2 c A) (hb : Matrix2 c B) :
    Tests c fun i => witnessPair (A i) (B i) :=
  (ha.trace.qlt (Works.const 0)).and (Tests.onSegment (ha.det hb)
    ((hb.trace.qle (Works.const 0)).ite (Works.const 1)
      (ha.trace.qneg.qdiv (hb.trace.qsub ha.trace))))

theorem TableTime.testPlane (h : PlaneTime (m := m) c L) (hm : ∀ i, 0 < m i) (u : Control) :
    Tests c fun i => switching u .free (m i) 2 (L i) := by
  have ht : Tests c (fun i => ∃ j, tr (L i j) < 0) := by
    refine Tests.anyFin h.modes ?_
    intro d hd hj
    exact (Matrix2.trace ((h.along Sigma.fst hd).coord (j := Sigma.snd) hj)).qlt (Works.const 0)
  have hp : Tests c (fun i => ∃ j k, witnessPair (L i j) (L i k)) := by
    refine Tests.anyFin h.modes ?_
    intro d hd hj
    have hh := h.along Sigma.fst hd
    refine Tests.anyFin hh.modes ?_
    intro e he hk
    have hL := hh.along Sigma.fst he
    exact Matrix2.good (hL.coord (j := fun z => z.1.2) (hj.along Sigma.fst he))
      (hL.coord (j := Sigma.snd) hk)
  exact ((h.canTurn.and ht).or (h.canTurn.not.and hp)).iff fun i => (planar_test (hm i) _ u).symm

theorem plane_poly (u : Control) :
    InP (restricted (fun _ d _ => d = 2) (switching u .free)) := by
  refine (Tests.fixedDim _ _ ?_).inP
  intro ι c m L hl hm _
  exact hl.testPlane hm u

end OpenLoop.Timed
end
