module

public import OpenSwitch.Proofs.SquareProof

/-!
Express the varying rank-one return as a quadratic matrix polynomial with a fixed image line.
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

variable {h : ℕ} {C : Circuit n h} {x y : QVec d}

theorem outer_range (hp : pairQ y x = 1) :
    Set.range (outer x y).mulVec = Set.range (fun t : ℚ => t • x) := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩; exact ⟨_,(outer_mul _ _ _).symm⟩
  · rintro ⟨t,rfl⟩
    change y ⬝ᵥ x = 1 at hp
    exact ⟨t • x,by rw [Matrix.mulVec_smul,outer_mul,hp,one_smul]⟩

theorem outer_project (hp : pairQ y x = 1) : Projection 1 (outer x y) := by
  change y ⬝ᵥ x = 1 at hp
  let U : Matrix (Fin d) (Fin 1) ℚ := Matrix.of fun i _ => x i
  let V : Matrix (Fin 1) (Fin d) ℚ := Matrix.of fun _ j => y j
  have he : V * U = 1 := by
    ext i j; fin_cases i; fin_cases j
    simpa [V,U,Matrix.mul_apply,dotProduct] using hp
  have ht : outer x y = U*V := by ext i j; simp [outer,U,V,Matrix.mul_apply]
  have hr : U.rank = 1 := by
    have hh := Matrix.rank_mul_le_right V U
    rw [he,Matrix.rank_one,Fintype.card_fin] at hh
    exact le_antisymm (by simpa using Matrix.rank_le_card_width U) hh
  rw [ht]
  refine ⟨by rw [Matrix.mul_assoc,← Matrix.mul_assoc V,he,Matrix.one_mul],
    le_antisymm ((Matrix.rank_mul_le_left _ _).trans hr.le) ?_⟩
  have hh := Matrix.rank_mul_le_left (U*V) U
  rwa [Matrix.mul_assoc,he,Matrix.mul_one,hr] at hh

def squareReturn (C : Circuit n h) (x : QVec 2) := outer (rootColumn C) (squareRow C x)
def squarePart (C : Circuit n h) (l : QVec 3) := outer (rootColumn C) (atRoot C l)

theorem return_poly (C : Circuit n h) (v : QVec 2) (hv : v 1=1) :
    squareReturn C v = squarePart C ![1,-1,0] + v 0 • squarePart C ![0,0,2] +
      v 0 ^ 2 • squarePart C ![1,1,0] := by
  ext i j
  simp [squareReturn,squarePart,outer,atRoot,squareRow,Matrix.vecMul,dotProduct,Fin.sum_univ_three,hv]
  ring

theorem root_nonzero (hp : pairQ y x = 1) : x ≠ 0 := by
  intro h; simp [h,pairQ] at hp

theorem varying {v : ℕ → QVec 2} {B : ℚ} (hb : 0 < B) (hv : EffectiveVector v)
    (hf : ∀ e, v e 1 = 1 ∧ |v e 0| ≤ B) (hp : ∀ e, pairQ (squareRow C (v e)) (rootColumn C)=1) :
    VaryingReturn fun e => squareReturn C (v e) :=
  ⟨fun e => v e 0,B,_,_,_,rootColumn C,EffectiveRat.iff.mpr (EffectiveVector.iff.mp hv 0),
    hb,root_nonzero (hp 0),fun e => ⟨(hf e).2,return_poly C _ (hf e).1,outer_project (hp e),
      outer_range (hp e)⟩⟩

theorem effective_five {P : Table m 5} {R : ℕ → RatMat 5} (h : VaryingReturn R) :
    EffectiveTable (fun e => fiveTable P (R e)) := by
  obtain ⟨q,_,X,Y,Z,_,hq,_,_,he⟩ := h
  have ht := EffectiveRat.iff.mp hq
  apply effective_of_entries
  intro i j k
  cases i using Fin.lastCases with
  | cast i =>
    simp only [fiveTable,append_cast]; exact Computable.const _
  | last =>
    simp only [fiveTable,append_last,fun e => (he e).2.1,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,pow_two]
    exact Primrec.rat_sub.to_comp.comp (Primrec.rat_add.to_comp.comp
      (Primrec.rat_add.to_comp.comp (Computable.const _) (Primrec.rat_mul.to_comp.comp ht (Computable.const _)))
      (Primrec.rat_mul.to_comp.comp (Primrec.rat_mul.to_comp.comp ht ht) (Computable.const _)))
      (Computable.const _)

end PolyCircuit
end OpenLoop
end
