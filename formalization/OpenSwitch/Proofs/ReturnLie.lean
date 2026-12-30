module

public import OpenSwitch.Proofs.LieTrace
public import OpenSwitch.Proofs.Propagation
public import OpenSwitch.Proofs.LiftModes

/-!
Pass cyclicity to the Lie algebras of the five-dimensional return and shifted gap families.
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

variable {C : Circuit n h} {u f : QVec 5}

theorem span_iff : OrbitsSpan C u f ↔
    CyclicCol (realize (projections C)) (asReal u) ∧ CyclicRow (realize (projections C)) (asReal f) :=
  and_congr col_iff row_iff

theorem projection_lie (ho : OrbitsSpan C u f) (hf : pairQ f u = 1)
    {L : Family (h+1) 5} (hL : ∀ S : Submodule ℝ (Mat 5), (1 : Mat 5) ∈ S →
      (∀ i, L i ∈ S) → outer (asReal u) (asReal f) ∈ S ∧
        ∀ i, realize (projections C) i ∈ S) :
    FullLie L ∧ Irreducible L := by
  apply UnitalLie.both
  intro S h₁ hs hc
  have he : asReal f ⬝ᵥ asReal u = 1 := by rw [← pair_real,hf]; norm_num
  exact cyclic_full hc he (hL S h₁ hs).1 (hL S h₁ hs).2
    (span_iff.mp ho).1 (span_iff.mp ho).2

theorem five_lie (ho : OrbitsSpan C u f) (hf : pairQ f u = 1) :
    let L := realize (fiveTable (projections C) (outer u f))
    FullLie L ∧ Irreducible L := by
  apply projection_lie ho hf
  intro S h₁ hs
  have he (i) := S.add_mem (hs i) h₁
  simp only [realize,fiveTable,realMat_sub,realMat_one,sub_add_cancel] at he
  exact ⟨by simpa using he (Fin.last h),fun i => by simpa [realize] using he i.castSucc⟩

theorem gap_lie (ho : OrbitsSpan C u f) (hf : pairQ f u = 1) :
    let L := realize (shifted (-1) (beforeGap (projections C) u f))
    FullLie L ∧ Irreducible L := by
  apply projection_lie ho hf
  intro S h₁ hs
  have he (i) := S.add_mem (hs i) (S.smul_mem ((-1:ℚ):ℝ) h₁)
  simp only [realize,shifted,realMat_sub,realMat_smul,realMat_one,sub_add_cancel,beforeGap] at he
  constructor
  · have hh := he (Fin.last h)
    rw [append_last,realMat_smul,realMat_sub,realMat_one,real_outer] at hh
    exact (S.sub_mem_iff_left h₁).mp ((S.smul_mem_iff (by norm_num : ((4:ℚ):ℝ) ≠ 0)).mp hh)
  · intro i
    have hh := he i.castSucc
    rw [append_cast,realMat_sub,realMat_one] at hh
    exact (S.sub_mem_iff_left h₁).mp hh

theorem initial_eval (C : Circuit n h) (f u : QVec 5) :
    evalQ (projections C) u f [] = pairQ f u := by simp [evalQ]

theorem initial_output (ha : FixedData A P) (ε : ℚ) :
    let C := circuit P ε
    output C (rootColumn C) [] = storedStart := by
  dsimp only [output,rootColumn]
  rw [disc_nil,Matrix.mul_one,Matrix.mulVec_mulVec,show (circuit P ε).V (circuit P ε).root * (circuit P ε).U
      ((circuit P ε).vertex (circuit P ε).root) = 1 from base_read ha ε,Matrix.one_mulVec]

end PolyCircuit
end OpenLoop
end
