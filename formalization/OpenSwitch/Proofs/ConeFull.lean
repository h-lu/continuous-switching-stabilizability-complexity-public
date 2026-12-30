module

public import OpenSwitch.Proofs.ConeShape
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
Show that the embedded Lorentz cones span the ambient space and generate a proper cone.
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

variable {h : ℕ} {P : Preset m n h} {A : Table m 2} {i j k : Fin n} {s : Fin h}

abbrev hullSpace (U : Fin n → Embed) := Submodule.span ℝ (polygonCone U)

theorem span_one (U : Fin n → Embed) (i : Fin n) (X : Vec 3) :
    (rectReal (U i)).mulVec X ∈ hullSpace U := by
  let a := max 0 (-leastValue X)
  have hp : Lorentz (a • timeVec) := lor_smul (le_max_left _ _) (by simp [Lorentz,timeVec])
  have hx : Lorentz (X+a • timeVec) := by
    rw [← sub_neg_eq_add,← neg_smul,least_cancel,neg_le]
    exact le_max_right _ _
  have hh := (hullSpace U).sub_mem (Submodule.subset_span (cone_one U i hx))
    (Submodule.subset_span (cone_one U i hp))
  rwa [Matrix.mulVec_add,add_sub_cancel_right] at hh

abbrev topPoint (v : Vec 2) : Vec 5 := ![1,v 0,v 1,0,0]

theorem top_mem (P : Preset m n h) (ε : ℚ) (i : Fin n) :
    topPoint (asReal (P.p i)) ∈ hullSpace (circuit P ε).U := by
  convert span_one (circuit P ε).U i timeVec using 1
  ext j; fin_cases j <;>
    simp [circuit,store,topPoint,asReal,rectReal,timeVec,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem root_mem (hs : FixedSlots P) (ε : ℚ) (x y : ℝ) :
    ![0,0,0,x,y] ∈ hullSpace (circuit P ε).U := by
  convert span_one (circuit P ε).U (P.vertex P.root) ![0,x,y] using 1
  have h₁ := offset_zero hs ε
  have h₂ : frame P (P.vertex P.root) = 1 := by
    rw [frame,root_edge hs hs.2.2.1]
  ext j; fin_cases j <;>
    simp [circuit,store,h₁,h₂,rectReal,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem full_space (S : Submodule ℝ (Vec 5)) {a b c : Vec 2}
    (ha : topPoint a ∈ S) (hb : topPoint b ∈ S) (hc : topPoint c ∈ S)
    (he : (b 0-a 0)*(c 1-a 1) ≠ (b 1-a 1)*(c 0-a 0))
    (hv : ∀ x y : ℝ, ![0,0,0,x,y] ∈ S) : S = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro w
  let D := (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)
  have hd : D ≠ 0 := sub_ne_zero.mpr he
  let x := w 1-w 0*a 0
  let y := w 2-w 0*a 1
  let s := (x*(c 1-a 1)-y*(c 0-a 0))/D
  let t := (y*(b 0-a 0)-x*(b 1-a 1))/D
  convert S.add_mem (S.add_mem (S.smul_mem (w 0) ha)
    (S.add_mem (S.smul_mem s (S.sub_mem hb ha)) (S.smul_mem t (S.sub_mem hc ha))))
    (hv (w 3) (w 4)) using 1
  ext i
  fin_cases i <;> simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] <;>
    simp [topPoint,s,t,x,y] <;> field_simp <;> unfold D <;> ring

theorem cone_full (ha : FixedData A P) (ε : ℚ) :
    (interior (polygonCone (circuit P ε).U)).Nonempty := by
  have hs := ha.2.2.2.1
  have hn := hs.1
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have hh := ha.2.2.2.2.1.2.2.1 i j k (by simp [i,j]) (by simp [i,k]) (by simp [j,k])
  have he : hullSpace (circuit P ε).U = ⊤ := by
    refine full_space _ (top_mem P ε i) (top_mem P ε j) (top_mem P ε k) ?_ (root_mem hs ε)
    simp only [Pi.sub_apply] at hh
    unfold asReal
    exact_mod_cast hh
  unfold hullSpace at he
  rw [(cone_convex _).interior_nonempty_iff_affineSpan_eq_top,
    affineSpan_eq_span_of_zero_mem (subset_affineSpan _ _ (cone_zero _)),he,
    Submodule.toAffineSubspace_top]

theorem cone_proper (ha : FixedData A P) (ε : ℚ) : ProperCone (polygonCone (circuit P ε).U) :=
  ⟨cone_closed (time_store P ε),cone_convex _,fun _ hu _ => cone_scale hu,
    fun _ => cone_pointed (time_store P ε),cone_full ha ε⟩

end PolyCircuit
end OpenLoop
end
