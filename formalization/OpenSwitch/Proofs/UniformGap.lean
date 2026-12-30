module

public import OpenSwitch.Proofs.GoodProjection

/-!
Prove local uniform separation of distinct roots using the first nonzero coefficient of the
distance test.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Decision
open Timed


open Polynomial

def residual (b k : ℕ) (c : ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ Finset.range (b+1), if k ≤ j then c j * t ^ (j-k) else 0

variable {a b k : ℕ} {f : ℝ → ℝ}
theorem residual_eq (h : Line b f) (hk : ∀ j < k, takeCoeff b f j = 0) (t : ℝ) :
    t^k * residual b k (takeCoeff b f) t = f t := by
  obtain ⟨hp,he,ec⟩ := h.interpolated
  rw [residual,Finset.mul_sum,← he,eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ec]
  split
  · next e => rw [mul_left_comm,← pow_add,Nat.add_sub_of_le e]
  · next e => rw [hk _ (lt_of_not_ge e),zero_mul,mul_zero]

theorem residual_zero (hk : k ≤ b) (c : ℕ → ℝ) : residual b k c 0 = c k := by
  rw [residual,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  · simp
  · intro j _ he
    split
    · next h => rw [zero_pow (by omega : j-k ≠ 0),mul_zero]
    · rfl

def Separated (f : ℝ → ℝ) (r : ℝ) :=
  ∀ x y : ℝ, f x = 0 → f y = 0 → |y-x| < r → y = x

variable {F : Vec (n+1) → ℝ}
theorem Good.dist_eq (h : Good b a k F) (y : Vec n) (t : ℝ) :
    t^k * residual (distBound b) k (fun j => project b a j F y) t =
      distanceTest a (fiber F y) t :=
  residual_eq (((h.bound y).weaken h.le).distance h.le) (fun j hj => h.low j hj y) t

theorem Good.separate (h : Good b a k F) (y : Vec n) (r : ℝ)
    (he : ∀ t : ℝ, |t| < r →
      residual (distBound b) k (fun j => project b a j F y) t ≠ 0) :
    Separated (fiber F y) r := by
  intro x z hx hz lt
  by_contra e
  have hu := h.dist_eq y (z-x)
  rw [distance_zero (h.bound y) h.pos hx hz] at hu
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr e)) (he _ lt) hu

theorem continuous_residual (b k : ℕ) {c : ℕ → Vec n → ℝ} (hc : ∀ j, Continuous (c j)) :
    Continuous fun p : Vec n × ℝ => residual b k (fun j => c j p.1) p.2 := by
  unfold residual
  refine continuous_finsetSum _ ?_
  intro j _
  by_cases e : k ≤ j
  · simp only [e,ite_true]
    exact ((hc j).comp continuous_fst).mul (continuous_snd.pow _)
  · simp only [e,ite_false]; exact continuous_const

theorem near_nonzero (R : Vec n × ℝ → ℝ) (hc : Continuous R) (y : Vec n)
    (h0 : R (y,0) ≠ 0) : ∃ r > 0, ∀ᶠ z in 𝓝 y, ∀ t : ℝ, |t| < r → R (z,t) ≠ 0 := by
  have hm : {p | R p ≠ 0} ∈ 𝓝 (y,(0:ℝ)) := hc.continuousAt.eventually_ne h0
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨r,hr,hV'⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r,hr,?_⟩
  filter_upwards [hU] with z hz t ht
  exact hUV (show (z,t) ∈ U ×ˢ V from ⟨hz,hV' (by simpa [Metric.mem_ball,Real.dist_eq] using ht)⟩)

theorem Good.local_gap (hf : Regular d F) (h : Good (d+2) a k F) (y : Vec n)
    (hy : project (d+2) a k F y ≠ 0) :
    ∃ r > 0, ∀ᶠ z in 𝓝 y, Separated (fiber F z) r := by
  let R := fun p : Vec n × ℝ =>
    residual (distBound (d+2)) k (fun j => project (d+2) a j F p.1) p.2
  have hc : Continuous R := continuous_residual _ _ (c:=fun j => project (d+2) a j F)
    fun j => (hf.projected h.le j).1
  have h0 : R (y,0) ≠ 0 := by unfold R; rw [residual_zero h.coeff]; exact hy
  obtain ⟨r,hr,hu⟩ := near_nonzero R hc y h0
  exact ⟨r,hr,hu.mono fun z hz => h.separate z r hz⟩

end Decision
end OpenLoop
end
