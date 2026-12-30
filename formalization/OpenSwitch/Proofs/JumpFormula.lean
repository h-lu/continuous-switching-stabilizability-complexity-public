module

public import OpenSwitch.Proofs.Predecessor

/-!
Separate the singular term of a cross-vertex readout from the bounded correction.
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

def pole (P : Preset m n h) (s : Fin h) (j : Fin n) : QVec 3 :=
  let i := P.vertex s
  pairQ (projRow (P.b i)) (P.p j-P.p i) • deep P s

abbrev crossRead (P : Preset m n h) (s : Fin h) (j : Fin n) (ε : ℚ) :=
  (circuit P ε).V s * (circuit P ε).U j

def firstOnly (v : QVec 3) : RatMat 3 := outer v ![1,0,0]

theorem first_r (v : QVec 3) (t : ℚ) (x : QVec 2) :
    (firstOnly v).mulVec (pack t x) = t • v := by
  ext i
  simp [firstOnly,outer,pack,Matrix.mulVec,dotProduct,Fin.sum_univ_three,mul_comm]

theorem first_real (v : QVec 3) (X : Vec 3) :
    (realMat (firstOnly v)).mulVec X = X 0 • asReal v := by
  ext i
  simp [firstOnly,outer,realMat,asReal,Matrix.mulVec,dotProduct,Fin.sum_univ_three,mul_comm]

theorem pole_pos (ha : FixedData A P) (hn : j ≠ P.vertex s) (hh : ¬ NextVertex j (P.vertex s)) :
    0 < leastValue (asReal (pole P s j)) := by
  have hb := (geometry ha (P.vertex s)).2.1
  have ht := (ha.2.2.2.2.1.2.2.2 _ _ (prev_next (P.vertex s))).2 j hn
    (by rintro rfl; exact hh (prev_next _))
  have hp : 0 < pairQ (projRow (P.b (P.vertex s))) (P.p j-P.p (P.vertex s)) := by
    rw [proj_pair]; exact div_pos ht (pair_pos hb)
  dsimp only [pole]
  rw [as_smul,least_smul (Rat.cast_nonneg.mpr hp.le)]
  exact mul_pos (Rat.cast_pos.mpr hp) (normal_interior ha s)

theorem interpolate (u v y z r : QVec 3) {ε : ℚ} (he : 0 < ε) :
    u + (v + ε • y + ε⁻¹ • (z + ε • r)) =
      ((1+ε)/2) • (u + (v + (1:ℚ) • y + (1:ℚ)⁻¹ • (z + (1:ℚ) • r))) +
      ((1-ε)/2) • (u + (v + (-1:ℚ) • y + (-1:ℚ)⁻¹ • (z + (-1:ℚ) • r))) +
      (ε⁻¹-ε) • z := by
  ext i
  simp
  field_simp
  ring

theorem offset_read (P : Preset m n h) (s : Fin h) (j : Fin n) (ε t : ℚ) (x : QVec 2) :
    let i := P.vertex s
    let b := projRow (P.b i)
    let w := projRow (chord P i)
    let p := t • (P.p j-P.p i)
    let y := (drift P j-drift P i).mulVec ((frame P j).mulVec x)
    (crossRead P s j ε).mulVec (pack t x) =
      pack t (((frame P i)⁻¹*frame P j).mulVec x) +
      (pairQ w p • tang P s + ε • (pairQ w y • tang P s) +
        ε⁻¹ • (t • pole P s j + ε • (pairQ b y • deep P s))) := by
  dsimp only [crossRead]
  rw [storage_composite]
  dsimp only [layout,pole]
  rw [← smul_sub,Matrix.smul_mulVec,correct_apply]
  have h₁ (v x y : QVec 2) : pairQ v (x+y) = pairQ v x + pairQ v y := by
    simp [pairQ,mul_add,Finset.sum_add_distrib]
  have h₂ (v x : QVec 2) (a : ℚ) : pairQ v (a • x) = a*pairQ v x := by
    simp [pairQ,mul_add,mul_left_comm]
  simp only [h₁,h₂,add_smul,mul_smul,smul_add]

theorem jump_formula (P : Preset m n h) (s : Fin h) (j : Fin n) {ε : ℚ} (he : 0 < ε) :
    crossRead P s j ε =
      ((1+ε)/2) • crossRead P s j 1 + ((1-ε)/2) • crossRead P s j (-1) +
      (ε⁻¹-ε) • firstOnly (pole P s j) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : QVec 3) = X
  rw [← pack_eta X]
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,offset_read,first_r]
  exact interpolate _ _ _ _ _ he

end PolyCircuit
end OpenLoop
end
