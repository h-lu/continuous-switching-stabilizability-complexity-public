module

public import OpenSwitch.Proofs.ReturnLie
public import OpenSwitch.Proofs.Squares
public import OpenSwitch.Proofs.PolygonPrograms
public import OpenSwitch.Proofs.LetterComputation

/-!
Choose a fixed circuit with sufficient gain for every target of the square test.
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

variable {R ε : ℚ} {B : ℕ} {f : QVec 2}

theorem square_start (ha : FixedData A P) (ε : ℚ) (hf : f 1 = 1) :
    let C := circuit P ε
    pairQ (squareRow C f) (rootColumn C) = 1 := by
  dsimp only
  rw [← initial_eval (circuit P ε),square_eq,eval_out,initial_output ha,← ray_start,square_ray]
  simp [pairQ,startLine,hf]

theorem square_test (ha : FixedData A P) (hr : Repeats P) (he : 0 < ε)
    (hl : LetterList D R A) (hf : SquareData A f B) (hn : f 0 < 0)
    (hc : Polygon A (circuit P ε) 1) (hg : 4*B^(2*(2*m)) ≤ P.G^4) :
    SquareTest A (circuit P ε) f := by
  have ho : OrbitsSpan (circuit P ε) (rootColumn (circuit P ε)) (squareRow (circuit P ε) f) := by
    rw [span_iff,square_eq]
    exact ⟨ambient_col ha he hl hc,ambient_row ha hr he hl hc
      (square_separates hl.1 hl.2.1 hn hf.2.1)⟩
  exact ⟨fun w => (square_split hl hf hc hg w).imp_left And.left,
    square_iff hl hf hc hg,square_power ha he hl hf hc hg,ho,five_lie ho (square_start ha ε hf.2.1)⟩

def squareGain (m B : ℕ) := 4*B^(2*(2*m))

theorem square_circuit {F : ℕ → QVec 2} (ha : EqualityLetters D R A F B)
    (hn : ∀ j, 2 ≤ j → F j 0 < 0) :
    let C := makeCircuit A 1 (squareGain m B)
    HasLayout C ∧ Polygon A C 1 ∧ 4*B^(2*(2*m)) ≤ C.G^4 ∧
      ∀ j, 2 ≤ j → F j 0 < 0 ∧ SquareTest A C (F j) := by
  have hl := ha.1
  have hs := fun i => (hl.2.2.2.2.2 i).1
  let k := squareGain m B
  let P := makePreset A k
  obtain ⟨hg,hp,hc⟩ := make_good A hl.1 hl.2.1 hs k (L := 1) zero_lt_one
  rw [Rat.cast_one] at hc
  have hf := (chosen_spec A hl.1 hl.2.1 hs k).2.1
  have hh : 4*B^(2*(2*m)) ≤ P.G^4 := hg.trans (Nat.le_self_pow (by decide) _)
  refine ⟨hp,hc,hh,?_⟩
  intro j hj
  obtain ⟨_,_,ht⟩ := ha.2.2.2.2
  have hy := ht j hj
  exact ⟨hn j hj,square_test hf (repeats_setup _ _ _) (fitted_pos P 1)
    hl ⟨ha.2.1,hy.1,hy.2.2⟩ (hn j hj) hc hh⟩

theorem square_source :
    ∃ (D R : ℚ) (m n h B : ℕ) (A : Table m 2) (f : ℕ → QVec 2) (C : Circuit n h),
      0 < m ∧ EqualityLetters D R A f B ∧
      HasLayout C ∧ Polygon A C 1 ∧ 4*B^(2*(2*m)) ≤ C.G^4 ∧
      ∀ j : ℕ, 2 ≤ j → (f j) 0 < 0 ∧ SquareTest A C (f j) := by
  obtain ⟨_,_,_,S,_,ht,_⟩ := Letters.letter_source
  obtain ⟨B,hb⟩ := S.equality ht
  obtain ⟨i,_⟩ := hb.1.2.2.2.1
  exact ⟨_,_,_,_,_,B,_,_,_,Nat.zero_lt_of_lt i.isLt,hb,square_circuit hb fun _ h => (S.row_bounds h).1⟩

end PolyCircuit
end OpenLoop
end
