module

public import OpenSwitch.Proofs.GraphMin

/-!
Derive the equalities on the support of a simplex minimizer and normalize a negative stationary
vector.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace ArrowProof
variable {M : Mat n} {p : Vec n}

theorem directional (hn : 0 < n) (hM : Symmetric M) (hp : Minimizer M p) (i : Fin n) :
    minimumQ M ≤ M.mulVec p i := by
  let e : Vec n := unit i
  let f : ℝ → ℝ := fun t => 2*(M.mulVec p i-minimumQ M) + t*(quad M e-minimumQ M)
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ f t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have hz (j : Fin n) : 0 ≤ (p + t • e) j :=
      add_nonneg (hp.1.1 _) (mul_nonneg ht.le ((Simplex.unit i).1 j))
    have hl := quad_ge_scaled (M := M) (h := minimumQ M)
      (fun p h => (minimumQ_least hn M).2 ⟨p,h,rfl⟩) hz
    have he : (∑ j, (p + t • e) j) = 1+t := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,hp.1.2,show ∑ j, e j = 1 from (Simplex.unit i).2,mul_one]
    have hh : e ⬝ᵥ M.mulVec p = M.mulVec p i := unit_dot ..
    rw [he,hM.quad_move,hp.2,hh] at hl
    apply nonneg_of_mul_nonneg_right _ ht
    unfold f
    linarith
  have hc : Continuous f := by unfold f; fun_prop
  have he : 0 ≤ f 0 := ge_of_tendsto (hc.continuousWithinAt.tendsto) hf
  unfold f at he
  linarith

theorem on_support (hn : 0 < n) (hM : Symmetric M) (hp : Minimizer M p)
    (i : Fin n) (hi : p i ≠ 0) : M.mulVec p i = minimumQ M := by
  have hs : ∑ j, p j * (M.mulVec p j - minimumQ M) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.1.2,one_mul]
    exact sub_eq_zero.mpr hp.2
  have hl := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hp.1.1 j) (sub_nonneg.mpr (directional hn hM hp j))).mp hs i (Finset.mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left hi)

def Stationary (M : Mat n) (x : Vec n) :=
  (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ ∀ i, x i ≠ 0 → M.mulVec x i = -1

theorem exists_stationary (hn : 0 < n) (hM : Symmetric M) (hh : minimumQ M < 0) :
    ∃ x, Stationary M x := by
  obtain ⟨p,hp⟩ := minimizer_exists hn M
  let c := -(minimumQ M)⁻¹
  have hc : 0 < c := neg_pos.mpr (inv_lt_zero.mpr hh)
  refine ⟨c • p,fun i => mul_nonneg hc.le (hp.1.1 i),?_,?_⟩
  · intro he
    have hv := (smul_eq_zero.mp he).resolve_left hc.ne'
    have h := hp.1.2
    simp [hv] at h
  · intro i hi
    have hv : p i ≠ 0 := fun e => hi (by simp [e])
    rw [Matrix.mulVec_smul,Pi.smul_apply,on_support hn hM hp i hv,smul_eq_mul]
    exact neg_mul _ _ |>.trans (congrArg Neg.neg (inv_mul_cancel₀ hh.ne))

theorem Stationary.negative (h : Stationary M p) : quad M p < 0 := by
  have he : quad M p = -∑ i, p i := by
    unfold quad
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p i = 0
    · simp [hi]
    · simp [h.2.2 i hi]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.2.1
  rw [he,neg_neg_iff_pos]
  exact Finset.sum_pos' (fun j _ => h.1 j)
    ⟨i,Finset.mem_univ i,lt_of_le_of_ne (h.1 i) (Ne.symm hi)⟩

end ArrowProof

end OpenLoop
end
