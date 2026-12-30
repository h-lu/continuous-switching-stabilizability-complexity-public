module

public import OpenSwitch.Proofs.CyclicOrbits

/-!
Isolate rank-one matrices with Lie brackets and extend their row and column factors by
cyclicity.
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

variable {L : Family m d} {S : Submodule ℝ (Mat d)} {u f : Vec d}

def Brackets (S : Submodule ℝ (Mat d)) :=
  ∀ A ∈ S, ∀ B ∈ S, A*B-B*A ∈ S

def UnitalLie (L : Family m d) :=
  ∀ S : Submodule ℝ (Mat d), (1:Mat d) ∈ S → (∀ i, L i ∈ S) → Brackets S → S=⊤

theorem isolate (hS : Brackets S) (hf : f ⬝ᵥ u = 1) (hR : outer u f ∈ S)
    {A : Mat d} (hA : A ∈ S) : A * outer u f ∈ S ∧ outer u f * A ∈ S := by
  let R := outer u f
  have hid : R*R=R := outer_idem (by rwa [gain_one])
  have hcross : R*A*R ∈ S := by rw [show R*A*R = _ from outer_sandwich u f A]; exact S.smul_mem _ hR
  have h₁ := hS _ hA _ hR
  have h₂ : (A*R-R*A)*R - R*(A*R-R*A) ∈ S := hS _ h₁ _ hR
  rw [sub_mul,mul_sub,Matrix.mul_assoc A,hid,← Matrix.mul_assoc R,← Matrix.mul_assoc R R,hid] at h₂
  have hh : (2:ℝ) • (A*R) ∈ S := by
    rw [two_smul,show A*R+A*R=(A*R-R*A*R-(R*A*R-R*A))+(A*R-R*A)+(R*A*R+R*A*R) by abel]
    exact S.add_mem (S.add_mem h₂ h₁) (S.add_mem hcross hcross)
  have h₃ := (S.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp hh
  exact ⟨h₃,by simpa only [R,sub_sub_cancel] using S.sub_mem h₃ h₁⟩

def colFactors (S : Submodule ℝ (Mat d)) (f : Vec d) : Submodule ℝ (Vec d) where
  carrier := {x | Matrix.vecMulVec x f ∈ S}
  zero_mem' := by simp
  add_mem' := fun {_ _} hx hy => by
    simp only [Set.mem_ofPred_eq,Matrix.add_vecMulVec]; exact S.add_mem hx hy
  smul_mem' := fun c _ hx => by
    simp only [Set.mem_ofPred_eq,Matrix.smul_vecMulVec]; exact S.smul_mem c hx

def rowFactors (S : Submodule ℝ (Mat d)) (u : Vec d) : Submodule ℝ (Vec d) where
  carrier := {y | Matrix.vecMulVec u y ∈ S}
  zero_mem' := by simp
  add_mem' := fun {_ _} hx hy => by
    simp only [Set.mem_ofPred_eq,Matrix.vecMulVec_add]; exact S.add_mem hx hy
  smul_mem' := fun c _ hx => by
    simp only [Set.mem_ofPred_eq,Matrix.vecMulVec_smul]; exact S.smul_mem c hx

theorem all_colFactors (hS : Brackets S) (hf : f ⬝ᵥ u = 1) (hR : outer u f ∈ S)
    (hL : ∀ i, L i ∈ S) (hu : CyclicCol L u) : colFactors S f = ⊤ := by
  refine hu _ ?_ hR
  intro i x hx
  change Matrix.vecMulVec x f ∈ S at hx
  change Matrix.vecMulVec ((L i).mulVec x) f ∈ S
  have hh := (isolate hS hf hR (hS _ (hL i) _ hx)).1
  change (_ - _) * Matrix.vecMulVec u f ∈ S at hh
  rw [sub_mul,Matrix.mul_vecMulVec (L i),Matrix.vecMulVec_mul x f (L i),Matrix.vecMulVec_mul_vecMulVec,
    hf,one_smul,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul] at hh
  exact (S.sub_mem_iff_left (S.smul_mem _ hx)).mp hh

theorem all_rowFactors (hS : Brackets S) (hf : f ⬝ᵥ u = 1) (hR : outer u f ∈ S)
    (hL : ∀ i, L i ∈ S) (hg : CyclicRow L f) : rowFactors S u = ⊤ := by
  refine hg _ ?_ hR
  intro i y hy
  change Matrix.vecMulVec u y ∈ S at hy
  change Matrix.vecMulVec u (Matrix.vecMul y (L i)) ∈ S
  have hh := (isolate hS hf hR (hS _ hy _ (hL i))).2
  change Matrix.vecMulVec u f * (_ - _) ∈ S at hh
  rw [mul_sub,Matrix.vecMulVec_mul u y,Matrix.mul_vecMulVec (L i),
    Matrix.vecMulVec_mul_vecMulVec,hf,one_smul,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul] at hh
  exact (S.sub_mem_iff_left (S.smul_mem _ hy)).mp hh

theorem cyclic_full (hS : Brackets S) (hf : f ⬝ᵥ u = 1) (hR : outer u f ∈ S)
    (hL : ∀ i, L i ∈ S) (hu : CyclicCol L u) (hg : CyclicRow L f) : S=⊤ := by
  have h₁ := all_colFactors hS hf hR hL hu
  have h₂ := all_rowFactors hS hf hR hL hg
  have prod (x y : Vec d) : Matrix.vecMulVec x y ∈ S := by
    have hx : Matrix.vecMulVec x f ∈ S := show x ∈ colFactors S f from h₁.symm ▸ Submodule.mem_top
    have hy : Matrix.vecMulVec u y ∈ S := show y ∈ rowFactors S u from h₂.symm ▸ Submodule.mem_top
    have hh := hS _ hx _ hy
    rw [Matrix.vecMulVec_mul_vecMulVec,hf,one_smul,
      Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul] at hh
    exact (S.sub_mem_iff_left (S.smul_mem _ hR)).mp hh
  apply Submodule.eq_top_iff'.mpr
  intro A
  have he : A = ∑ i, Matrix.vecMulVec (fun j => A j i) (Pi.single i 1) := by
    ext j k; simp [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.single_apply]
  rw [he]
  exact S.sum_mem fun _ _ => prod _ _

end PolyCircuit
end OpenLoop
end
