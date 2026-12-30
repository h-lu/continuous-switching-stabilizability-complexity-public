module

public import OpenSwitch.Proofs.DiagonalLimit

/-!
Realize the limiting readout by finite words and keep track of both strict signs.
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

variable {R δ : ℚ} {C : Circuit n h} {p : List (Fin m)} {e : ℕ}

theorem east_strict (hl : LetterList D R A) (hd : 0 < δ) (hu : δ ≤ 1/2) (p : List (Fin m)) :
    0 < pairQ (signed δ (weight δ)) ((actQ (discrete A p)).mulVec (ray east)) := by
  have ht : 0 < (discrete A p).det := by rw [planar_det hl]; exact pow_pos hl.1 _
  let x := (discrete A p).mulVec east
  have hx : Exterior R (asReal x) := by
    rw [show asReal x = _ from (real_mulVec (discrete A p) east).symm]
    exact exterior_product hl p _ (by simp [Exterior,east,asReal])
  have hx' : R*|x 1| ≤ x 0 := by
    change (R:ℝ)*|(x 1:ℝ)| ≤ (x 0:ℝ) at hx
    exact_mod_cast hx
  have hx₀ : 2*|x 1| ≤ |x 0| :=
    (mul_le_mul_of_nonneg_right hl.2.2.1.le (abs_nonneg _)).trans (hx'.trans (le_abs_self _))
  have hn : 0 < x 0^2 + x 1^2 := by
    have hv : x ≠ 0 := by
      intro h
      have he := Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht.ne'))
        (show (discrete A p).mulVec east = (discrete A p).mulVec 0 by rw [Matrix.mulVec_zero]; exact h)
      simpa [east] using congrFun he 0
    by_contra! he
    apply hv
    ext i; fin_cases i
    · exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0),sq_nonneg (x 1)] : x 0^2=0)
    · exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0),sq_nonneg (x 1)] : x 1^2=0)
  rw [ray_apply,pair_right]
  exact mul_pos (inv_pos.mpr ht) ((mul_pos (weight_pos hd) hn).trans_le
    (signed_lower hd hu (weight_bound hd hu) x (.inr hx₀)))

theorem start_strict (hl : LetterList D R A) (hd : 0 < δ)
    (hs : Separated A δ e) (hh : Halt e) :
    ∃ p, pairQ (signed δ (weight δ)) ((actQ (discrete A p)).mulVec storedStart) < 0 := by
  obtain ⟨p,hy,hx⟩ := hs.1 hh
  have ht : 0 < (discrete A p).det := by rw [planar_det hl]; exact pow_pos hl.1 _
  refine ⟨p,?_⟩
  rw [← ray_start,ray_apply,pair_right,signed_ray,hx]
  apply mul_neg_of_pos_of_neg (inv_pos.mpr ht)
  have hn := mul_pos (sq_pos_of_pos hd) (sq_pos_of_ne_zero hy)
  unfold weight
  linarith only [hn]

theorem focus_read (hl : LetterList D R A) (hc : Polygon A C 1) (k : ℕ) :
    CanRead C (focus (D^k)) := by
  induction k with
  | zero =>
    rw [pow_zero,focus_one]
    exact read_all hc.1 hc.2.2.1 []
  | succ k ih =>
    obtain ⟨i,hi⟩ := hl.2.2.2.1
    rw [pow_succ,← focus_mul]
    exact ih.mul (by simpa only [disc_cons,disc_nil,one_mul,hi] using read_all hc.1 hc.2.2.1 [i])

theorem focus_eval (hl : LetterList D R A) (hc : Polygon A C 1) (hd : 0 < δ)
    (p : List (Fin m)) (k : ℕ) (w : List (Fin h)) :
    ∃ z : List (Fin h), ∃ a : ℚ, 0 < a ∧ ∀ y : QVec 5,
      evalQ (projections C) y (signs C δ true) z =
        a * through (signed δ (weight δ)) (discrete A p) (output C y w) (D^k) := by
  obtain ⟨l,b,hb,he⟩ := (read_all hc.1 hc.2.2.1 p).mul (focus_read hl hc k)
  have ht := pow_pos hl.1 k
  refine ⟨w++C.root::l,(weight δ)⁻¹*b*(D^k)⁻¹,
    mul_pos (mul_pos (inv_pos.mpr (weight_pos hd)) hb) (inv_pos.mpr ht),fun y => ?_⟩
  rw [sign_one_eq,eval_scaled,prefix_output,he,Matrix.smul_mulVec,pair_right,actQ_mul,
    ← Matrix.mulVec_mulVec,show actQ (focus (D^k)) = (D^k)⁻¹ • quad (focus (D^k)) by rw [actQ,focus_det],Matrix.smul_mulVec,Matrix.mulVec_smul,pair_right]
  simp only [through,weight,mul_assoc]

end PolyCircuit
end OpenLoop
end
