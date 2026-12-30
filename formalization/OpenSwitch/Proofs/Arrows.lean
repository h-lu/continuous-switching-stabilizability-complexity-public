module

public import OpenSwitch.Proofs.Spectral
public import OpenSwitch.Proofs.Euler

/-!
# Symmetric arrows and the simplex
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

section
variable {K : Type} {M : Matrix (Fin n) (Fin n) K} {p q : Fin n → K} {a b : K}

@[simp] theorem border_tl (i j : Fin n) :
    border M p q b i.castSucc j.castSucc = M i j := by simp [border]

@[simp] theorem border_tr (i : Fin n) :
    border M p q b i.castSucc (Fin.last n) = p i := by simp [border]

@[simp] theorem border_bl (j : Fin n) :
    border M p q b (Fin.last n) j.castSucc = q j := by simp [border]

@[simp] theorem border_br : border M p q b (Fin.last n) (Fin.last n) = b := by simp [border]

def front (x : Fin (n+1) → K) (i : Fin n) := x i.castSucc

variable [Field K]

theorem border_mul_top (x : Fin (n+1) → K) (i : Fin n) :
    (border M p q b).mulVec x i.castSucc =
      M.mulVec (front x) i + p i * x (Fin.last n) := by
  simp only [Matrix.mulVec,dotProduct,front]
  rw [Fin.sum_univ_castSucc]
  simp only [border_tl,border_tr]

theorem border_mul_last (x : Fin (n+1) → K) :
    (border M p q b).mulVec x (Fin.last n) =
      q ⬝ᵥ front x + b * x (Fin.last n) := by
  simp only [Matrix.mulVec,dotProduct,front]
  rw [Fin.sum_univ_castSucc]
  simp only [border_bl,border_br]

theorem arrow_top (x : Fin (n+1) → K) (i : Fin n) :
    (arrow M a b p).mulVec x i.castSucc =
      -a * x i.castSucc + M.mulVec p i * x (Fin.last n) := by
  rw [arrow,border_mul_top,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

theorem arrow_last (x : Fin (n+1) → K) :
    (arrow M a b p).mulVec x (Fin.last n) =
      p ⬝ᵥ front x - b * x (Fin.last n) := by
  rw [arrow,border_mul_last,neg_mul,← sub_eq_add_neg]

theorem mul_unit (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    M.mulVec (unit j) i = M i j := by
  simp [Matrix.mulVec,dotProduct,unit]

theorem unit_length (i : Fin n) : length₂ (unit i : Vec n) = 1 := by
  simp [length₂,unit]

end

theorem realMat_arrow (M : RatMat n) (a b : ℚ) (p : Fin n → ℚ) :
    realMat (arrow M a b p) = arrow (realMat M) a b (fun i => p i) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [realMat,arrow,Matrix.mulVec,dotProduct,Matrix.one_apply,apply_ite]
  split <;> simp_all

theorem complex_arrow (M : Mat n) (a b : ℝ) (p : Vec n) :
    complexify (arrow M a b p) = arrow (complexify M) a b (fun i => p i) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [complexify,arrow,Matrix.mulVec,dotProduct,Matrix.one_apply,apply_ite]
  split <;> simp_all

theorem mix_arrows {p : Vec n} (hp : Simplex p) (M : Mat n) (a b : ℝ) :
    mix (arrows M a b) p = arrow M a b p := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp [mix,Matrix.sum_apply,arrows,arrow,← Finset.sum_mul,hp.2]
  · simp [mix,Matrix.sum_apply,arrows,arrow,unit]
  · simp [mix,Matrix.sum_apply,arrows,arrow,Matrix.mulVec,dotProduct,unit,mul_comm]
  · simp [mix,Matrix.sum_apply,arrows,arrow,← Finset.sum_mul,hp.2]

theorem hull_arrows (M : Mat n) (a b : ℝ) (B : Mat (n+1)) :
    InHull (arrows M a b) B ↔ ∃ p, Simplex p ∧ B = arrow M a b p := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,mix_arrows hp _ _ _⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,(mix_arrows hp M a b).symm⟩

theorem continuous_arrow (M : Mat n) (a b : ℝ) : Continuous (arrow M a b) := by
  apply continuous_matrix
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp only [arrow,border_tl,border_tr,border_bl,border_br,Matrix.mulVec,dotProduct] <;>
    fun_prop

theorem continuous_quad (M : Mat n) : Continuous (quad M) := by
  unfold quad Matrix.mulVec dotProduct
  fun_prop

theorem Symmetric.eq_transpose {M : Mat n} (hM : Symmetric M) : M.transpose = M :=
  Matrix.ext fun i j => hM j i

theorem Symmetric.swap_dot {M : Mat n} (hM : Symmetric M) (p q : Vec n) :
    p ⬝ᵥ M.mulVec q = q ⬝ᵥ M.mulVec p := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hM.eq_transpose,dotProduct_comm]

theorem quad_smul (M : Mat n) (c : ℝ) (p : Vec n) :
    quad M (c • p) = c^2 * quad M p := by
  change (c • p) ⬝ᵥ M.mulVec (c • p) = c^2 * (p ⬝ᵥ M.mulVec p)
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]

theorem minimumQ_least (hn : 0 < n) (M : Mat n) :
    IsLeast {v | ∃ p, Simplex p ∧ v = quad M p} (minimumQ M) := by
  obtain ⟨p,hp,h⟩ := (compact_simplex n).exists_isMinOn
    ⟨_,Simplex.unit ⟨0,hn⟩⟩ (continuous_quad M).continuousOn
  have hl : IsLeast {v | ∃ p, Simplex p ∧ v = quad M p} (quad M p) :=
    ⟨⟨p,hp,rfl⟩,by rintro _ ⟨q,hq,rfl⟩; exact h hq⟩
  rwa [minimumQ,hl.csInf_eq]

theorem minimizer_exists (hn : 0 < n) (M : Mat n) : ∃ p, Minimizer M p := by
  obtain ⟨p,hp,he⟩ := (minimumQ_least hn M).1
  exact ⟨p,hp,he.symm⟩

theorem quad_ge_scaled {M : Mat n} {h : ℝ} (hb : ∀ p, Simplex p → h ≤ quad M p)
    {z : Vec n} (hz : ∀ i, 0 ≤ z i) :
    h * (∑ i, z i)^2 ≤ quad M z := by
  let r := ∑ i, z i
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => hz i
  rcases hr.eq_or_lt with h0|hpos
  · have he : z = 0 := by
      ext i
      exact le_antisymm ((Finset.single_le_sum (s := Finset.univ) (f := z) (fun j _ => hz j)
        (Finset.mem_univ i)).trans_eq h0.symm) (hz i)
    simp [he,quad]
  · have hp : Simplex (r⁻¹ • z) :=
      ⟨fun i => mul_nonneg (inv_nonneg.mpr hr) (hz i),by
        simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
        exact inv_mul_cancel₀ hpos.ne'⟩
    have he := mul_le_mul_of_nonneg_right (hb _ hp) (sq_nonneg r)
    rw [quad_smul, mul_comm _ (quad _ _), mul_assoc,← mul_pow,inv_mul_cancel₀ hpos.ne',
      one_pow,mul_one] at he
    exact he

end OpenLoop
end
