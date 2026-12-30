module

public import OpenSwitch.Proofs.RootWords
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Characterize generation of the full row and column spaces by finite products.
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

variable {u f : QVec d} {T : Table m d} {S : Submodule ℝ (Vec d)}

theorem dual_coordinates (φ : Module.Dual ℝ (Vec d)) :
    ∃ y : Vec d, ∀ x, φ x = x ⬝ᵥ y := by
  refine ⟨fun i => φ (Pi.single i 1),?_⟩
  intro x
  have he : ∑ i, x i • (Pi.single i 1 : Vec d) = x := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← he]
  simp [map_sum,dotProduct]

theorem full_of_dual (h : ∀ y, (∀ x ∈ S, x ⬝ᵥ y = 0) → y = 0) : S = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S x).mp
  intro φ hφ
  obtain ⟨y,he⟩ := dual_coordinates φ
  have hy := h y (fun v hv => (he v).symm.trans ((Submodule.mem_dualAnnihilator φ).mp hφ v hv))
  rw [he,hy,dotProduct_zero]

theorem dot_null {x : Vec d} (h : ∀ y, y ⬝ᵥ x = 0) : x = 0 := by
  ext i; simpa using h (Pi.single i (1:ℝ))

def ColStable (L : Family m d) (S : Submodule ℝ (Vec d)) :=
  ∀ i, ∀ x ∈ S, (L i).mulVec x ∈ S
def RowStable (L : Family m d) (S : Submodule ℝ (Vec d)) :=
  ∀ i, ∀ x ∈ S, Matrix.vecMul x (L i) ∈ S

def CyclicCol (L : Family m d) (u : Vec d) :=
  ∀ S : Submodule ℝ (Vec d), ColStable L S → u ∈ S → S=⊤
def CyclicRow (L : Family m d) (f : Vec d) :=
  ∀ S : Submodule ℝ (Vec d), RowStable L S → f ∈ S → S=⊤

theorem ColStable.word (hs : ColStable (realize T) S) (w : List (Fin m)) {x : Vec d} (hx : x ∈ S) :
    (realMat (discrete T w)).mulVec x ∈ S := by
  induction w generalizing x with
  | nil => simpa
  | cons i w ih =>
    rw [disc_cons,realMat_mul,← Matrix.mulVec_mulVec]
    exact ih (hs i _ hx)

theorem RowStable.word (hs : RowStable (realize T) S) (w : List (Fin m)) {x : Vec d} (hx : x ∈ S) :
    Matrix.vecMul x (realMat (discrete T w)) ∈ S := by
  induction w with
  | nil => simpa
  | cons i w ih =>
    rw [disc_cons,realMat_mul,← Matrix.vecMul_vecMul]
    exact hs i _ ih

def colSpace (T : Table m d) (u : QVec d) :=
  Submodule.span ℝ (Set.range fun w => asReal ((discrete T w).mulVec u))

def rowSpace (T : Table m d) (f : QVec d) :=
  Submodule.span ℝ (Set.range fun w => asReal (Matrix.vecMul f (discrete T w)))

theorem col_contains (T : Table m d) (u : QVec d) : asReal u ∈ colSpace T u :=
  Submodule.subset_span ⟨[],by simp⟩

theorem row_contains (T : Table m d) (f : QVec d) : asReal f ∈ rowSpace T f :=
  Submodule.subset_span ⟨[],by simp⟩

theorem col_stable (T : Table m d) (u : QVec d) : ColStable (realize T) (colSpace T u) := by
  intro i x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,rfl⟩ := hy
    exact Submodule.subset_span ⟨w++[i],by
      simp [disc_append,realize,real_mulVec,Matrix.mulVec_mulVec]⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ h => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ h

theorem row_stable (T : Table m d) (f : QVec d) : RowStable (realize T) (rowSpace T f) := by
  intro i x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,rfl⟩ := hy
    exact Submodule.subset_span ⟨i::w,by simp [realize,real_row,Matrix.vecMul_vecMul]⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [Matrix.add_vecMul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ h => rw [Matrix.smul_vecMul]; exact Submodule.smul_mem _ _ h

theorem col_iff : colSpace T u = ⊤ ↔ CyclicCol (realize T) (asReal u) := by
  refine ⟨fun h S hs hu => ?_,fun h => h _ (col_stable T u) (col_contains _ _)⟩
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  dsimp only
  rw [← real_mulVec]
  exact hs.word w hu

theorem row_iff : rowSpace T f = ⊤ ↔ CyclicRow (realize T) (asReal f) := by
  refine ⟨fun h S hs hf => ?_,fun h => h _ (row_stable T f) (row_contains _ _)⟩
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  dsimp only
  rw [← real_row]
  exact hs.word w hf

end PolyCircuit
end OpenLoop
end
