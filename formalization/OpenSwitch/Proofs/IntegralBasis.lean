module

public import OpenSwitch.Proofs.LiftModes

/-!
Produce real diagonalizations with integral eigenvalues and transport them through the lift.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace IntegralDiagonal

variable {A S T : Mat d}

theorem of_span (h : ∀ V : Submodule ℝ (Vec d),
    (∀ x : Vec d, ∀ z : ℤ, A.mulVec x = (z:ℝ) • x → x ∈ V) → V = ⊤) :
    IntegralDiagonal A := by
  let E := {x : Vec d | ∃ z : ℤ, A.mulVec x = (z:ℝ) • x}
  have he : Submodule.span ℝ E = ⊤ := h _ fun x z hx => Submodule.subset_span ⟨z,hx⟩
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent ℝ E
  let B : Module.Basis b ℝ (Vec d) := Module.Basis.mk hi (by rw [Subtype.range_coe,hs,he])
  let e := B.indexEquiv (Pi.basisFun ℝ (Fin d))
  let C := B.reindex e
  have hv (j : Fin d) : ∃ z : ℤ, A.mulVec (C j) = (z:ℝ) • C j := by
    rw [show C = B.reindex e from rfl,Module.Basis.reindex_apply]
    exact hb (by simp [B])
  choose z hz using hv
  let M : Mat d := Matrix.of fun i j => C j i
  refine ⟨M,z,?_,?_⟩
  · exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp (show LinearIndependent ℝ M.col from
        C.linearIndependent))).ne_zero
  · ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (hz j) i

theorem idem (ha : A*A=A) : IntegralDiagonal A := by
  apply of_span
  intro V hv
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx := hv (A.mulVec x) 1 (by rw [Matrix.mulVec_mulVec,ha,Int.cast_one,one_smul])
  have hy := hv (x - A.mulVec x) 0 (by
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,ha,sub_self,Int.cast_zero,zero_smul])
  simpa using V.add_mem hy hx

theorem conjugate (hp : InversePair S T) (ha : IntegralDiagonal A) : IntegralDiagonal (S*A*T) := by
  obtain ⟨U,z,hu,he⟩ := ha
  refine ⟨S*U,z,?_,?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp hp.unit).ne_zero hu
  · rw [mul_assoc (S*A),← mul_assoc T,hp.ts,one_mul,mul_assoc,he,mul_assoc]

theorem affine (ha : IntegralDiagonal A) (r s : ℤ) :
    IntegralDiagonal ((r:ℝ) • A + (s:ℝ) • (1 : Mat d)) := by
  obtain ⟨U,z,hu,he⟩ := ha
  refine ⟨U,fun i => r*z i+s,hu,?_⟩
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,he]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.mul_diagonal,smul_eq_mul,Int.cast_add,Int.cast_mul]
  ring

theorem damped (ha : A*A=A) : IntegralDiagonal (A-1) := by
  simpa [sub_eq_add_neg] using (idem ha).affine 1 (-1)

end IntegralDiagonal

namespace Lift

variable {P : Mat d}

theorem aux_incl (a : ℝ) (P : Mat d) (x : Vec d) :
    (auxiliary a P).mulVec (inclusion d x) = inclusion d (P.mulVec x - a • x) := by
  refine (show _ = inclusion d ((P - a • 1).mulVec x) from aux_act P a 0 x).trans ?_
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]

theorem aux_integral (hp : P*P=P) (a : ℕ) : IntegralDiagonal (auxiliary (a:ℝ) P) := by
  apply IntegralDiagonal.of_span
  intro V hv
  apply Submodule.eq_top_iff'.mpr
  intro x
  let y := Fin.tail x
  have hn := hv (Fin.cons (x 0) (0 : Vec d)) 0 (by
    rw [aux_act,Matrix.mulVec_zero,Int.cast_zero,zero_smul]; ext i
    cases i using Fin.cases <;> simp)
  have hx := hv (inclusion d (P.mulVec y)) (1-a) (by
    rw [aux_incl,Matrix.mulVec_mulVec,hp,Int.cast_sub,Int.cast_one,Int.cast_natCast,sub_smul,
      one_smul,map_sub,map_smul])
  have hy := hv (inclusion d (y-P.mulVec y)) (-a) (by
    rw [aux_incl,Matrix.mulVec_sub,Matrix.mulVec_mulVec,hp,sub_self,zero_sub,map_neg,map_smul,
      Int.cast_neg,Int.cast_natCast,neg_smul])
  have ht := V.add_mem hy hx
  rw [← map_add,sub_add_cancel] at ht
  rw [cons_incl,map_zero,zero_add] at hn
  simpa only [y,← cons_incl,Fin.cons_self_tail] using V.add_mem ht hn

end Lift
end OpenLoop
end
