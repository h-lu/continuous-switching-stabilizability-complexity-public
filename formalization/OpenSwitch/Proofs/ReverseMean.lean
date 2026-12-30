module

public import OpenSwitch.Proofs.ClosedTrips

/-!
Expand a gain for a convex mean into a weighted sum of gains for finite words.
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

theorem pair_real (u v : QVec d) : (pairQ u v:ℝ) = asReal u ⬝ᵥ asReal v := by
  simp [asReal,pairQ,dotProduct]

theorem rect_mul (U : Matrix (Fin n) (Fin d) ℚ) (x : QVec d) :
    (rectReal U).mulVec (asReal x) = asReal (U.mulVec x) := by
  ext i; simp [rectReal,asReal,Matrix.mulVec,dotProduct]

theorem rect_row (U : Matrix (Fin n) (Fin d) ℚ) (x : QVec n) :
    Matrix.vecMul (asReal x) (rectReal U) = asReal (Matrix.vecMul x U) := by
  ext i; simp [rectReal,asReal,Matrix.vecMul,dotProduct]

theorem rect_mult (U : Matrix (Fin n) (Fin m) ℚ) (V : Matrix (Fin m) (Fin d) ℚ) :
    rectReal (U*V) = rectReal U * rectReal V := by
  ext i j; simp [rectReal,Matrix.mul_apply]

def evalQ (P : Table m d) (u f : QVec d) (w : List (Fin m)) : ℚ :=
  pairQ f ((discrete P w).mulVec u)

theorem cast_eval (P : Table m d) (u f : QVec d) (w : List (Fin m)) :
    (evalQ P u f w:ℝ) = gain (asReal f) (realMat (discrete P w)) (asReal u) := by
  rw [evalQ,pair_real,gain_dot,real_mulVec]

theorem gain_mix (p : Vec m) (f u : Vec d) (M : Family m d) (L R : Mat d) :
    gain f (L*mix M p*R) u = ∑ i, p i * gain f (L*M i*R) u := by
  unfold gain mix
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem paired_mean (P : Table m d) (u f : QVec d) (r : ℝ)
    (h : ∀ w, 2*r ≤ (evalQ P u f w:ℝ) + evalQ P u f w.reverse)
    (p : Vec m) (hp : Simplex p) (k : ℕ) :
    r ≤ gain (asReal f) (mix (realize P) p ^ k) (asReal u) := by
  let W := fun w => realMat (discrete P w)
  let B := mix (realize P) p
  let F := fun A => gain (asReal f) A (asReal u)
  have he (k : ℕ) (l z : List (Fin m)) :
      2*r ≤ F (W l * B^k * W z) + F (W z.reverse * B^k * W l.reverse) := by
    induction k generalizing l z with
    | zero =>
      simpa only [cast_eval,List.reverse_append,disc_append,realMat_mul,pow_zero,mul_one,F,W]
        using h (z++l)
    | succ k ih =>
      let J := fun i => F (W l * B^k * realize P i * W z)
      let K := fun i => F (W z.reverse * realize P i * (B^k * W l.reverse))
      have hi (i) : 2*r ≤ J i+K i := by
        simpa only [J,K,W,realize,List.reverse_append,List.reverse_singleton,disc_append,
          disc_cons,disc_nil,one_mul,realMat_mul,mul_assoc] using ih l (z++[i])
      have h₁ : F (W l * B^(k+1) * W z) = ∑ i, p i * J i := by
        rw [pow_succ,← mul_assoc]
        exact gain_mix _ _ _ _ _ _
      have h₂ : F (W z.reverse * B^(k+1) * W l.reverse) = ∑ i, p i * K i := by
        rw [pow_succ',← mul_assoc (W z.reverse),mul_assoc]
        exact gain_mix _ _ _ _ _ _
      rw [h₁,h₂,← Finset.sum_add_distrib]
      calc
        2*r = ∑ i, p i*(2*r) := by rw [← Finset.sum_mul,hp.2,one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hi i) (hp.1 i)
  have ht := he k [] []
  simp only [W,F,disc_nil,realMat_one,one_mul,mul_one,List.reverse_nil] at ht
  change r ≤ gain (asReal f) (B^k) (asReal u)
  linarith

end PolyCircuit
end OpenLoop
end
