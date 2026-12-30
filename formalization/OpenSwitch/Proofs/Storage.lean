module

public import OpenSwitch.Proofs.Offsets

/-!
Combine the three internal coordinates and the two polygon coordinates to obtain rank-three
projections.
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

abbrev pack {K : Type} (t : K) (x : Fin 2 → K) := ![t,x 0,x 1]
abbrev pack5 {K : Type} (t : K) (p y : Fin 2 → K) := ![t,p 0,p 1,y 0,y 1]
abbrev space {K : Type} (x : Fin 3 → K) := ![x 1,x 2]
theorem pack_eta {K : Type} (x : Fin 3 → K) : pack (x 0) (space x) = x := by
  ext i; fin_cases i <;> rfl

def store (p : QVec 2) (F O : RatMat 2) : Injection :=
  let W := O*F
  !![1,0,0; p 0,W 0 0,W 0 1; p 1,W 1 0,W 1 1; 0,F 0 0,F 0 1; 0,F 1 0,F 1 1]

def read (p : QVec 2) (F O : RatMat 2) (T : Readout) : Retraction :=
  let w := T.mulVec p
  let Z := T*O
  !![1-w 0,T 0 0,T 0 1,-Z 0 0,-Z 0 1;
    -w 1,T 1 0,T 1 1,F 0 0-Z 1 0,F 0 1-Z 1 1;
    -w 2,T 2 0,T 2 1,F 1 0-Z 2 0,F 1 1-Z 2 1]

theorem store_eval (p : QVec 2) (F O : RatMat 2) (t : ℚ) (x : QVec 2) :
    (store p F O).mulVec (pack t x) =
      pack5 t (t • p+O.mulVec (F.mulVec x)) (F.mulVec x) := by
  rw [Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;> simp [store,pack5,pack,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three]
    <;> ring

theorem read_eval (p : QVec 2) (F O : RatMat 2) (T : Readout) (t : ℚ) (q y : QVec 2) :
    (read p F O T).mulVec (pack5 t q y) =
      pack t (F.mulVec y) + T.mulVec (q-t • p-O.mulVec y) := by
  rw [Matrix.mulVec_sub,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;> simp [read,pack5,pack,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_five]
    <;> ring

def circuit (P : Preset m n h) (ε : ℚ) : Circuit n h :=
  let L := layout P ε
  ⟨P.vertex,P.root,P.pre,
    fun i => store (P.p i) (frame P i) (L.offset i),
    fun s => let i := P.vertex s
             read (P.p i) (frame P i)⁻¹ (L.offset i) (L.correction s),P.G⟩

variable {ε : ℚ}

theorem layout_maps (P : Preset m n h) (ε : ℚ) : LayoutMaps (circuit P ε) (layout P ε) :=
  ⟨fun _ _ _ => store_eval _ _ _ _ _,fun _ _ _ _ => read_eval _ _ _ _ _ _ _⟩

theorem storage_composite (P : Preset m n h) (ε : ℚ) (s : Fin h) (j : Fin n)
    (t : ℚ) (x : QVec 2) :
    let i := P.vertex s
    let C := circuit P ε
    let L := layout P ε
    (C.V s*C.U j).mulVec (pack t x) =
      pack t (((frame P i)⁻¹*frame P j).mulVec x) +
      (L.correction s).mulVec
        (t • (P.p j-P.p i) + (L.offset j-L.offset i).mulVec ((frame P j).mulVec x)) := by
  dsimp only [circuit]
  rw [← Matrix.mulVec_mulVec,store_eval,read_eval,Matrix.mulVec_mulVec,
    Matrix.sub_mulVec,smul_sub]
  congr 2
  abel

theorem stay (ha : FixedData A P) (ε : ℚ) (s : Fin h) :
    (circuit P ε).V s * (circuit P ε).U (P.vertex s) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : QVec 3) = X
  rw [← pack_eta X,storage_composite]
  simp [frame_inv ha]

theorem rank_U {U : Injection} {V : Retraction} (h : V*U = 1) : U.rank = 3 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_width U
  · have hh := Matrix.rank_mul_le_right V U
    rw [h,Matrix.rank_one,Fintype.card_fin] at hh
    exact hh

theorem projection {U : Injection} {V : Retraction} (h : V*U = 1) : Projection 3 (U*V) := by
  refine ⟨by rw [Matrix.mul_assoc,← Matrix.mul_assoc V,h,Matrix.one_mul],le_antisymm ?_ ?_⟩
  · exact (Matrix.rank_mul_le_left _ _).trans (rank_U h).le
  · have hh := Matrix.rank_mul_le_left (U*V) U
    rw [Matrix.mul_assoc,h,Matrix.mul_one,rank_U h] at hh
    exact hh

theorem before_eval (ha : FixedData A P) (hε : 0 < ε) (he : NextVertex j (P.vertex s))
    (t : ℚ) (x : QVec 2) :
    let i := P.vertex s
    let C := circuit P ε
    (C.V s*C.U j).mulVec (pack t x) =
      pack t (((frame P i)⁻¹*frame P j).mulVec x) +
      t • tang P s + pairQ (Matrix.vecMul (P.column i) (frame P j)) x • deep P s := by
  obtain ⟨hw,hb,ht⟩ := geometry ha (P.vertex s)
  have hc (a b c : QVec 2) : (outer a b).mulVec c = pairQ b c • a :=
    outer_apply a b c
  dsimp only
  rw [storage_composite]
  rw [offset_step ha ε he,Matrix.smul_mulVec,hc,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_smul,Matrix.mulVec_smul,smul_comm ε,← add_assoc]
  have h₁ : pairQ (P.column (P.vertex s)) ((frame P j).mulVec x) =
      pairQ (Matrix.vecMul (P.column (P.vertex s)) (frame P j)) x := Matrix.dotProduct_mulVec _ _ _
  rw [h₁]
  have h₂ : P.p j-P.p (P.vertex s) = chord P (P.vertex s) := by rw [chord,next_prev he]
  rw [h₂]
  dsimp only [layout]
  rw [correct_w _ _ _ hw ht,correct_b _ _ hε hb ht]

end PolyCircuit
end OpenLoop
end
