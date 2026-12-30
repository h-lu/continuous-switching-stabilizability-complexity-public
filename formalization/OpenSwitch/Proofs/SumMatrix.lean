module

public import OpenSwitch.Proofs.Spectral
public import OpenSwitch.Proofs.Codec
public import Mathlib.Analysis.Calculus.Deriv.Prod
/-! Imaginary spectra for block sums and Kronecker sums. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Coefficient

variable {I J : Type} [Fintype I] [Fintype J]

def Pure (A : Matrix I I ℂ) :=
  ∀ z : ℂ, ∀ x : I → ℂ, x ≠ 0 → A.mulVec x = z • x → z.re = 0

theorem Pure.zero : Pure (0 : Matrix I I ℂ) := by
  intro z x hx he
  rw [Matrix.zero_mulVec] at he
  exact (smul_eq_zero.mp he.symm).resolve_right hx ▸ Complex.zero_re

theorem common_vector {B C : Matrix I I ℂ} {z : ℂ} (hc : Commute B C)
    {x : I → ℂ} (hx : x ≠ 0) (he : C.mulVec x = z • x) :
    ∃ w : ℂ, ∃ y : I → ℂ, y ≠ 0 ∧ B.mulVec y = w • y ∧ C.mulVec y = z • y := by
  let V := Module.End.eigenspace (Matrix.toLin' C) z
  have hne : V ≠ ⊥ := by
    have hv : x ∈ V := Module.End.mem_eigenspace_iff.mpr he
    intro h
    rw [h] at hv
    exact hx hv
  let : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hrest : ∀ y ∈ V, (Matrix.toLin' B) y ∈ V := by
    intro y hy
    have h : C.mulVec y = z • y := Module.End.mem_eigenspace_iff.mp hy
    apply Module.End.mem_eigenspace_iff.mpr
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.mulVec_mulVec,hc.symm.eq,
      ← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul]
  obtain ⟨w,hw⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' B).restrict hrest)
  obtain ⟨v,hv⟩ := hw.exists_hasEigenvector
  have hb : B.mulVec v.val = w • v.val := congrArg Subtype.val hv.apply_eq_smul
  exact ⟨w,v.val,fun hh => hv.2 (Subtype.ext hh),hb,
    Module.End.mem_eigenspace_iff.mp v.property⟩

theorem Pure.add {A B : Matrix I I ℂ} (ha : Pure A) (hb : Pure B) (hc : Commute A B) :
    Pure (A+B) := by
  intro z x hx he
  obtain ⟨w,y,hy,h₁,h₂⟩ := common_vector (Commute.refl A |>.add_right hc) hx he
  rw [Matrix.add_mulVec,h₁] at h₂
  have h₃ : B.mulVec y = (z-w) • y := by rw [sub_smul,← h₂,add_sub_cancel_left]
  have hw := hb _ _ hy h₃
  rw [Complex.sub_re,ha _ _ hy h₁,sub_zero] at hw
  exact hw

section Block
variable {K : Type} [CommRing K]

def direct (A : Matrix I I K) (B : Matrix J J K) : Matrix (I ⊕ J) (I ⊕ J) K :=
  Matrix.fromBlocks A 0 0 B

theorem direct_inl (A : Matrix I I K) (B : Matrix J J K) (x : I ⊕ J → K) (i : I) :
    (direct A B).mulVec x (.inl i) = A.mulVec (fun k => x (.inl k)) i := by
  simp [direct,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

theorem direct_inr (A : Matrix I I K) (B : Matrix J J K) (x : I ⊕ J → K) (j : J) :
    (direct A B).mulVec x (.inr j) = B.mulVec (fun k => x (.inr k)) j := by
  simp [direct,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

theorem direct_mul (A A' : Matrix I I K) (B B' : Matrix J J K) :
    direct A B * direct A' B' = direct (A*A') (B*B') := by
  apply Matrix.mulVec_injective
  ext x k
  cases k <;> simp [← Matrix.mulVec_mulVec,direct_inl,direct_inr]

theorem direct_commute {A A' : Matrix I I K} {B B' : Matrix J J K}
    (ha : Commute A A') (hb : Commute B B') : Commute (direct A B) (direct A' B') := by
  rw [Commute,SemiconjBy,direct_mul,direct_mul,ha.eq,hb.eq]

theorem Pure.directPure {A : Matrix I I ℂ} {B : Matrix J J ℂ} (ha : Pure A) (hb : Pure B) :
    Pure (direct A B) := by
  intro z x hx he
  by_cases h : (fun i => x (.inl i)) = 0
  · have hn : (fun j => x (.inr j)) ≠ 0 := by
      intro hh
      apply hx; ext k; cases k
      · exact congrFun h _
      · exact congrFun hh _
    exact hb z _ hn (funext fun j => by simpa only [direct_inr,Pi.smul_apply] using congrFun he (.inr j))
  · exact ha z _ h (funext fun i => by simpa only [direct_inl,Pi.smul_apply] using congrFun he (.inl i))

end Block


section Kron

variable {K : Type} [CommRing K]

def rowOp (J : Type) (A : Matrix I I K) : Matrix (I × J) (I × J) K :=
  Matrix.of fun i j => if i.2 = j.2 then A i.1 j.1 else 0

def colOp (I : Type) (B : Matrix J J K) : Matrix (I × J) (I × J) K :=
  Matrix.of fun i j => if i.1 = j.1 then B i.2 j.2 else 0

def tensor (A : Matrix I I K) (B : Matrix J J K) : Matrix (I × J) (I × J) K :=
  rowOp J A + colOp I B

theorem row_apply (A : Matrix I I K) (x : I × J → K) (i : I) (j : J) :
    (rowOp J A).mulVec x (i,j) = A.mulVec (fun k => x (k,j)) i := by
  simp [rowOp,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,ite_mul]

theorem col_apply (B : Matrix J J K) (x : I × J → K) (i : I) (j : J) :
    (colOp I B).mulVec x (i,j) = B.mulVec (fun k => x (i,k)) j := by
  simp [colOp,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,ite_mul]

theorem row_mul (J : Type) [Fintype J] (A A' : Matrix I I K) :
    rowOp J A * rowOp J A' = rowOp J (A*A') := by
  apply Matrix.mulVec_injective
  funext x ⟨i,j⟩
  simp [← Matrix.mulVec_mulVec,row_apply]

theorem col_mul (I : Type) [Fintype I] (B B' : Matrix J J K) :
    colOp I B * colOp I B' = colOp I (B*B') := by
  apply Matrix.mulVec_injective
  funext x ⟨i,j⟩
  simp [← Matrix.mulVec_mulVec,col_apply]

theorem row_col (A : Matrix I I K) (B : Matrix J J K) :
    Commute (rowOp J A) (colOp I B) := by
  rw [Commute,SemiconjBy]
  apply Matrix.mulVec_injective
  funext x ⟨i,j⟩
  simp only [← Matrix.mulVec_mulVec,row_apply,col_apply]
  unfold Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem tensor_commute {A A' : Matrix I I K} {B B' : Matrix J J K}
    (ha : Commute A A') (hb : Commute B B') : Commute (tensor A B) (tensor A' B') := by
  have hr : Commute (rowOp J A) (rowOp J A') := by
    rw [Commute,SemiconjBy,row_mul,row_mul,ha.eq]
  have hc : Commute (colOp I B) (colOp I B') := by
    rw [Commute,SemiconjBy,col_mul,col_mul,hb.eq]
  exact (hr.add_right (row_col A B')).add_left ((row_col A' B).symm.add_right hc)

theorem Pure.tensorPure {A : Matrix I I ℂ} {B : Matrix J J ℂ} (ha : Pure A) (hb : Pure B) :
    Pure (tensor A B) := by
  apply Pure.add _ _ (row_col A B)
  · intro z x hx he
    obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hx
    apply ha z (fun k => x (k,j)) (fun h => hij (congrFun h i))
    ext l : 1
    simpa only [row_apply,Pi.smul_apply] using congrFun he (l,j)
  · intro z x hx he
    obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hx
    apply hb z (fun k => x (i,k)) (fun h => hij (congrFun h j))
    ext l : 1
    simpa only [col_apply,Pi.smul_apply] using congrFun he (i,l)

end Kron

def toField (K : Type) [Field K] [CharZero K] (A : Matrix I I ℚ) := A.map (fun q => (q:K))

variable (K : Type) [Field K] [CharZero K]

omit [Fintype I] [Fintype J] in
@[simp] theorem cast_direct (A : Matrix I I ℚ) (B : Matrix J J ℚ) :
    toField K (direct A B) = direct (toField K A) (toField K B) := by
  ext i j
  cases i <;> cases j <;> simp [toField,direct]

omit [Fintype I] [Fintype J] in
@[simp] theorem cast_tensor (A : Matrix I I ℚ) (B : Matrix J J ℚ) :
    toField K (tensor A B) = tensor (toField K A) (toField K B) := by
  ext i j
  by_cases h : i.1 = j.1 <;> by_cases h' : i.2 = j.2 <;>
    simp [toField,tensor,rowOp,colOp,h,h']

omit [Fintype I] in
@[simp] theorem cast_zero : toField K (0 : Matrix I I ℚ) = 0 := by ext; simp [toField]

end Coefficient
end OpenLoop
end
