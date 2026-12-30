module

public import OpenSwitch.Proofs.ReverseTrips

/-!
Read all planar products at the root by embedding and projecting the completed circuit.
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

variable {C : Circuit n h} {w : List (Fin h)} {ε : ℚ} {p : List (Fin m)}

theorem base_read {P : Preset m n h} (ha : FixedData A P) (ε : ℚ) :
    (circuit P ε).V (circuit P ε).root * (circuit P ε).U (base P) = 1 := stay ha _ _

abbrev entrance (C : Circuit n h) := C.U (C.vertex C.root)
abbrev exitMap (C : Circuit n h) := C.V C.root

def CanRead (C : Circuit n h) (M : RatMat 2) :=
  ∃ (w : List (Fin h)) (a : ℚ), 0 < a ∧
    exitMap C * discrete (projections C) w * entrance C = a • actQ M

theorem CanRead.mul (hm : CanRead C M) (hn : CanRead C N) : CanRead C (M*N) := by
  obtain ⟨l,a,ha,h₁⟩ := hm
  obtain ⟨r,b,hb,h₂⟩ := hn
  refine ⟨r++C.root::l,a*b,mul_pos ha hb,?_⟩
  rw [disc_append,disc_cons,actQ_mul,← smul_smul,← Matrix.mul_smul,← Matrix.smul_mul,← h₁,← h₂]
  simp only [projections,exitMap,entrance,Matrix.mul_assoc]

theorem CanRead.closed (hm : CanRead C M) :
    ∃ (w : List (Fin h)) (a : ℚ), 0 < a ∧
      discrete (projections C) w * entrance C = a • (entrance C * actQ M) ∧
      exitMap C * discrete (projections C) (C.root::w.dropLast) = a • (actQ M * exitMap C) := by
  obtain ⟨w,a,ha,he⟩ := hm
  refine ⟨w++[C.root],a,ha,?_,?_⟩
  · rw [disc_append,disc_cons,disc_nil,one_mul,← Matrix.mul_smul,← he]
    simp only [projections,exitMap,entrance,Matrix.mul_assoc]
  · rw [List.dropLast_concat,disc_cons,← Matrix.smul_mul,← he]
    simp only [projections,exitMap,entrance,Matrix.mul_assoc]

theorem CanRead.stores (hm : CanRead C M) {x y : QVec 3}
    (heq : (actQ M).mulVec x = y) :
    ∃ (w : List (Fin h)) (a : ℚ), 0 < a ∧
      (discrete (projections C) w).mulVec ((entrance C).mulVec x) = a • (entrance C).mulVec y := by
  obtain ⟨w,a,ha,he,_⟩ := hm.closed
  exact ⟨_,_,ha,by rw [Matrix.mulVec_mulVec,he,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,heq]⟩

theorem can_read (hg : 1 < C.G) (hc : CircuitActions A C)
    (hp : List.Sublist p (List.finRange m++List.finRange m)) :
    CanRead C (discrete A p) := by
  obtain ⟨w,_,_,he⟩ := hc.2 p hp
  have hn : 0 < C.G := by omega
  refine ⟨w,(C.G:ℚ)^4,by positivity,?_⟩
  have ht : realMat (exitMap C * discrete (projections C) w * entrance C) =
      realMat ((C.G:ℚ)^4 • actQ (discrete A p)) :=
    Matrix.ext_of_mulVec_single fun i => (he _).trans (act_real _ _ _ _ _).symm
  ext i j
  exact Rat.cast_injective (α := ℝ) (congrFun (congrFun ht i) j)

theorem read_all (hg : 1 < C.G) (hc : CircuitActions A C) (p : List (Fin m)) :
    CanRead C (discrete A p) := by
  induction p with
  | nil => exact can_read hg hc (List.nil_sublist _)
  | cons i p ih =>
    have hi : List.Sublist [i] (List.finRange m++List.finRange m) :=
      List.singleton_sublist.mpr (List.mem_append_left _ (List.mem_finRange _))
    simpa using ih.mul (can_read hg hc hi)

theorem read_image (hg : 1 < C.G) (hc : CircuitActions A C) (p : List (Fin m)) :
    ∃ (w : List (Fin h)) (a : ℚ), 0 < a ∧
      output C (rootColumn C) w = a • ((actQ (discrete A p)).mulVec storedStart) := by
  obtain ⟨w,a,ha,he⟩ := read_all hg hc p
  refine ⟨w,a,ha,?_⟩
  rw [output,rootColumn,Matrix.mulVec_mulVec,← Matrix.smul_mulVec]
  exact congrArg (fun U => Matrix.mulVec U storedStart) he

theorem read_planar {u : QVec 5} (hh : PathsFrom A C j u)
    (hw : Forward C j w) :
    ∃ (r : ℕ) (p : List (Fin m)), moves C j w = n*r+(if j=C.pre then 1 else 0) ∧
      p.length ≤ 2*m*r ∧ output C u w =
        ((C.G:ℚ)^(4*r)*(discrete A p).det⁻¹) • ray ((discrete A p).mulVec startLine) := by
  obtain ⟨r,p,hr,hl,hp⟩ := (hh w).2 hw
  refine ⟨r,p,hr,hl,as_inj ?_⟩
  rw [← smul_smul,← ray_apply,ray_start,← Matrix.smul_mulVec,← real_mulVec,act_real]
  exact hp

theorem planar_det {R : ℚ} (hl : LetterList D R A) (p : List (Fin m)) :
    (discrete A p).det = D^p.length := by
  induction p with
  | nil => simp
  | cons i p ih =>
    rw [disc_cons,Matrix.det_mul,ih,(hl.2.2.2.2.2 i).1.2,List.length_cons,pow_succ]

end PolyCircuit
end OpenLoop
end
