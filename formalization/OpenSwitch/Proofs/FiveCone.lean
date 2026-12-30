module

public import OpenSwitch.Proofs.FiveReturn
public import OpenSwitch.Proofs.ProjectionFlow

/-!
Check the fixed polygon cone for every ordinary projection and for the varying return.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace PolyCircuit
variable {D E : ℚ} {M N : RatMat 2} {X Y : Vec 3}

variable {h : ℕ} {C : Circuit n h}

theorem ordinary (hc : JumpBounds C 1) (s : Fin h) : Projection 3 (projections C s) :=
  (hc.2.2 s).2.1

theorem ordinary_cone (hc : JumpBounds C 1) (s : Fin h)
    (x : Vec 5) (hx : x ∈ polygonCone C.U) :
    (realMat (projections C s)).mulVec x ∈ polygonCone C.U := by
  change (rectReal (C.U (C.vertex s) * C.V s)).mulVec x ∈ _
  rw [rect_mult,← Matrix.mulVec_mulVec]
  exact cone_one _ _ ((hc.2.2 s).2.2.1 x hx)

theorem return_cone (hc : JumpBounds C 1) (f : QVec 2)
    (x : Vec 5) (hx : x ∈ polygonCone C.U) :
    (realMat (squareReturn C f)).mulVec x ∈ polygonCone C.U := by
  have hz : asReal (rootColumn C) ∈ polygonCone C.U := by
    rw [rootColumn,← rect_mul]; exact cone_one _ _ lor_stored
  rw [squareReturn,real_outer,outer_mul,square_eq,atRoot,← rect_row,← Matrix.dotProduct_mulVec]
  exact cone_scale hz ((mul_nonneg (by positivity)
    (lor_iff.mp ((hc.2.2 C.root).2.2.1 x hx))).trans (square_lower_real f _))

theorem projection_cone {P : RatMat 5} (h : P*P = P) {U : Fin n → Embed}
    (hf : ∀ x ∈ polygonCone U, (realMat P).mulVec x ∈ polygonCone U)
    (t : ℝ) (ht : 0 < t) (x : Vec 5) (hx : x ∈ polygonCone U) :
    (flow (realMat (P-1)) t).mulVec x ∈ polygonCone U := by
  rw [realMat_sub,realMat_one,Hold.flow_idem (Hold.real_idem h) ht.le,
    Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  exact cone_plus (cone_scale hx (Real.exp_pos _).le) (cone_scale (hf x hx)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))))

theorem common_cone (hc : JumpBounds C 1) {v : ℕ → QVec 2}
    (hp : ∀ e, pairQ (squareRow C (v e)) (rootColumn C)=1) :
    CommonPolygon (fun e => fiveTable (projections C) (squareReturn C (v e))) C.U := by
  refine ⟨hc.2.1,?_,?_⟩
  · intro i
    obtain ⟨s,rfl⟩ := hc.1.2.2.2.2.2.1 i
    exact rank_U (hc.2.2 s).1
  intro e i
  cases i using Fin.lastCases with
  | cast j =>
    simp only [fiveTable,realize,append_cast]
    exact projection_cone (ordinary hc j).1 (ordinary_cone hc j)
  | last =>
    simp only [fiveTable,realize,append_last]
    exact projection_cone (outer_project (hp e)).1 (return_cone hc (v e))

end PolyCircuit
end OpenLoop
end
