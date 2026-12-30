module

public import OpenSwitch.Proofs.EdgeProducts

/-!
Recover the stored values after a complete traversal, including the step from the predecessor.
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

variable {w : List (Fin h)} {ε : ℚ}

theorem full_trip (ha : FixedData A P) (hw : March P (base P) w)
    (he : stop P (base P) w = base P) :
    ∃ r : ℕ, w.length=n*r ∧ (labels P w).length ≤ 2*m*r ∧
      discrete (operation P) w = (P.G:ℚ)^(4*r) • actQ (discrete A (labels P w)) := by
  induction w using WellFounded.induction (measure (List.length (α := Fin h))).wf with
  | h w ih =>
  have hs := ha.2.2.2.1
  rcases closed_length hs hw he with rfl|hl
  · exact ⟨0,by simp [labels]⟩
  obtain ⟨u,z,rfl,hu,hz,hlt⟩ := split_lap hs hw hl
  rw [stop_append,hu.end_eq hs] at he
  obtain ⟨r,hr,hp,ht⟩ := ih z hlt hz he
  obtain ⟨hp',ht'⟩ := lap_run ha hu
  have hq := hp'.length_le
  rw [List.length_append,List.length_finRange] at hq
  have hn := ((lap_iff hs).mp hu).2
  rw [show labels P (u++z) = labels P u++labels P z from List.filterMap_append]
  refine ⟨r+1,by rw [List.length_append,hr,hn,Nat.mul_succ,Nat.add_comm],
    by rw [List.length_append,Nat.mul_succ]; omega,?_⟩
  rw [disc_append,ht,ht',disc_append,actQ_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← pow_add,Nat.mul_succ]


theorem pre_base (hs : FixedSlots P) : NextVertex P.pre (base P) := by
  rw [NextVertex,hs.2.2.2.1,Nat.mod_self]; exact hs.2.2.1

theorem pre_ne (hs : FixedSlots P) : P.pre ≠ base P :=
  next_ne (by have := hs.1; omega) (pre_base hs)

theorem root_operation (hs : FixedSlots P) :
    operation P P.root = axisBoost P.E ![-1,0] := by
  rw [operation,factor,slotBoost,root_edge hs hs.2.2.1]
  cases P.alt P.root <;> simp

theorem no_tag (hs : FixedSlots P) : tag P P.root = none := by
  rw [tag,signpost,root_edge hs hs.2.2.1]; cases P.alt P.root <;> rfl

theorem root_right (ha : FixedData A P) :
    operation P P.root * axisBoost P.E ![1,0] = 1 := by
  rw [root_operation ha.2.2.2.1]; exact axis_inverse ((sq_nonneg _).trans_lt ha.2.1)

theorem last_read (ha : FixedData A P) (he : 0 < ε) :
    (circuit P ε).V (circuit P ε).root*(circuit P ε).U (circuit P ε).pre = operation P P.root :=
  predecessor ha he (pre_base ha.2.2.2.1)

theorem prior_cancel (ha : FixedData A P) (he : 0 < ε) :
    let C := circuit P ε
    (C.V C.root*C.U C.pre).det ≠ 0 ∧
    (projections C C.root).mulVec (priorColumn C) = rootColumn C := by
  dsimp only [projections,priorColumn,rootColumn]
  rw [last_read ha he,Matrix.inv_eq_right_inv (root_right ha)]
  refine ⟨Matrix.det_ne_zero_of_right_inverse (root_right ha),?_⟩
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (axisBoost _ _),last_read ha he,root_right ha,Matrix.mul_one]

theorem pre_trip (ha : FixedData A P) (hw : March P P.pre w)
    (he : stop P P.pre w = base P) :
    ∃ r : ℕ, w.length=n*r+1 ∧ (labels P w).length ≤ 2*m*r ∧
      discrete (operation P) w * axisBoost P.E ![1,0] =
        (P.G:ℚ)^(4*r) • actQ (discrete A (labels P w)) := by
  have hs := ha.2.2.2.1
  cases w with
  | nil => exact (pre_ne hs he).elim
  | cons s w =>
    obtain ⟨hj,hh⟩ := march_step.mp hw
    have hv : P.vertex s = base P := (next_iff.mp hj).trans (next_iff.mp (pre_base hs)).symm
    have hr := root_unique hs ((congrArg Fin.val hv).trans hs.2.2.1)
    subst s
    obtain ⟨r,hl,hp,hq⟩ := full_trip ha hh he
    have ht : labels P (P.root::w) = labels P w := by
      rw [labels,List.filterMap_cons,no_tag hs]; rfl
    rw [ht,List.length_cons,disc_cons,mul_assoc,root_right ha,mul_one]
    exact ⟨r,by rw [hl],hp,hq⟩

theorem act_real (A : Table m 2) (p : List (Fin m)) (G r : ℕ) (X : Vec 3) :
    (realMat ((G:ℚ)^r • actQ (discrete A p))).mulVec X =
      (G:ℝ)^r • symAction (discrete A p) X := by
  rw [realMat_smul,Matrix.smul_mulVec,actQ_eq,Rat.cast_pow,Rat.cast_natCast]

theorem read_value (P : Preset m n h) (ε : ℚ) (w : List (Fin h)) (X : Vec 3) :
    readCircuit (circuit P ε) w X =
      (realMat (value P ε (base P) (w++[P.root]))).mulVec X := by
  rw [readCircuit,close_value]; rfl

theorem read_stored (P : Preset m n h) (ε : ℚ) (w : List (Fin h)) (j : Fin n) (x : QVec 3) :
    let C := circuit P ε
    asReal ((C.V C.root * discrete (projections C) w).mulVec ((C.U j).mulVec x)) =
      (realMat (value P ε j (w++[P.root]))).mulVec (asReal x) := by
  dsimp only
  rw [Matrix.mulVec_mulVec,close_value,real_mulVec]

theorem selected (ha : FixedData A P) (he : 0 < ε) : SelectedActions A P (circuit P ε) := by
  have hs := ha.2.2.2.1
  refine ⟨visits hs _,?_,?_⟩
  · intro w hw
    have hh := forward_iff.mp hw
    obtain ⟨r,hr,hp,hq⟩ := full_trip ha hh.march ((route_end _ _ _).trans (close_end _ _ _))
    dsimp only
    rw [move_count,taken_eq]
    refine ⟨r,hr,hp,fun X => ?_⟩
    rw [read_value,hh.value_eq ha he,hq,act_real]
  · intro w hw
    have hh := forward_iff.mp hw
    obtain ⟨r,hr,hp,hq⟩ := pre_trip ha hh.march ((route_end _ _ _).trans (close_end _ _ _))
    dsimp only
    rw [move_count,taken_eq]
    refine ⟨r,hr,hp,?_⟩
    rw [priorColumn,last_read ha he,Matrix.inv_eq_right_inv (root_right ha),read_stored,
      show (circuit P ε).pre=P.pre from rfl,hh.value_eq ha he,real_mulVec,Matrix.mulVec_mulVec,hq,← real_mulVec,act_real]

theorem implemented (ha : FixedData A P) (he : 0 < ε) : Implemented A P ε (circuit P ε) :=
  ⟨realizes ha he,selected ha he⟩

end PolyCircuit
end OpenLoop
end
