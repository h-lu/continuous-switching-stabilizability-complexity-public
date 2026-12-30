module

public import OpenSwitch.Proofs.ThreePowers
public import OpenSwitch.Proofs.ReadKernel

/-!
Read powers of the contracting letter to generate row and column directions at the root.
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

variable {C : Circuit n h} {S : Submodule ℝ (Vec 5)} {R ε : ℚ} {l : QVec 3}

theorem read_powers (hl : LetterList D R A) (hc : Polygon A C 1) (k : ℕ) :
    CanRead C (contracting (D^k)) := by
  obtain ⟨i,hi⟩ := hl.2.2.2.2.1
  have hg := read_all hc.1 hc.2.2.1
  induction k with
  | zero => rw [pow_zero,contracting_one]; exact hg []
  | succ k ih =>
    have hm : CanRead C (contracting D) := by simpa [hi,contracting] using hg [i]
    rw [pow_succ,← contracting_mul]; exact ih.mul hm

theorem root_col (hl : LetterList D R A) (hc : Polygon A C 1)
    (hs : ColStable (realize (projections C)) S) (hz : asReal (rootColumn C) ∈ S) :
    ∀ X, (rectReal (entrance C)).mulVec X ∈ S := by
  let W := S.comap (rectReal (entrance C)).mulVecLin
  have hw : W=⊤ := by
    apply full_of_dual
    intro y hy
    apply col_separates hl.1 hl.2.1
    intro k
    apply hy
    obtain ⟨w,a,ha,he,_⟩ := (read_powers hl hc k).closed
    have ht := hs.word w hz
    rw [real_mulVec,rootColumn,Matrix.mulVec_mulVec] at ht
    change asReal ((discrete _ w * entrance C).mulVec storedStart) ∈ S at ht
    rw [he,Matrix.smul_mulVec,as_smul,← Matrix.mulVec_mulVec,← rect_mul,← real_mulVec] at ht
    rw [Submodule.mem_comap,Matrix.mulVecLin_apply]
    exact (S.smul_mem_iff (Rat.cast_pos (K := ℝ) |>.mpr ha).ne').mp ht
  intro X
  exact show X ∈ W from hw.symm ▸ Submodule.mem_top

theorem root_row (hl : LetterList D R A) (hc : Polygon A C 1)
    (hs : RowStable (realize (projections C)) S) (hf : asReal (atRoot C l) ∈ S)
    (ht : Separates D l) : ∀ X, Matrix.vecMul X (rectReal (exitMap C)) ∈ S := by
  let W := S.comap (rectReal (exitMap C)).vecMulLinear
  have hw : W=⊤ := by
    apply full_of_dual
    intro y hy
    apply ht
    intro k
    rw [Matrix.dotProduct_mulVec]
    apply hy
    obtain ⟨w,a,ha,_,he⟩ := (read_powers hl hc k).closed
    have hz := hs.word (C.root::w.dropLast) hf
    rw [Submodule.mem_comap,Matrix.vecMulLinear_apply]
    apply (S.smul_mem_iff (Rat.cast_pos (K := ℝ) |>.mpr ha).ne').mp
    rw [real_row,rect_row,← as_smul,Matrix.vecMul_vecMul,← Matrix.vecMul_smul,← he,← Matrix.vecMul_vecMul]
    rw [real_row] at hz
    exact hz
  intro X
  exact show X ∈ W from hw.symm ▸ Submodule.mem_top

theorem boost_det {v : Vec 2} (hv : length₂ v = 1) (θ : ℝ) : (boost v θ).det=1 := by
  calc
    _ = Real.cosh θ*(1+(Real.cosh θ-1)*(v 0^2+v 1^2)) -
        Real.sinh θ^2*(v 0^2+v 1^2) := by simp [boost,Matrix.det_fin_three]; ring
    _ = 1 := by rw [unit_sq hv]; linear_combination Real.cosh_sq_sub_sinh_sq θ

theorem cross_unit (ha : FixedData A P) (he : 0 < ε) (hj : NextVertex j (P.vertex s)) :
    IsUnit (realMat (crossRead P s j ε)) := by
  obtain ⟨v,θ,_,hd⟩ := details ha hj
  rw [crossRead,predecessor ha he hj,operation,realMat_smul,hd.mat,
    Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,boost_det hd.unit,mul_one]
  exact (isUnit_iff_ne_zero.mpr hd.amp.ne').pow _

end PolyCircuit
end OpenLoop
end
