module

public import OpenSwitch.Proofs.Parabola

/-!
Prove uniqueness of the polygon vertices, strict support away from an edge and noncollinearity.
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

variable {i j k : Fin n}

theorem next_irrev (hn : 2 < n) (ha : NextVertex i j) (hb : NextVertex j i) : False := by
  have := next_cases ha
  have := next_cases hb
  omega

theorem strict_support (hn : 2 < n) (he : 2 ∣ n) (i : Fin n) :
    ∃ f : QVec 2, ∀ j : Fin n, i ≠ j → 0 < pairQ f (point j-point i) := by
  obtain ⟨ha,ha'⟩ := point_support he (prev_next i)
  obtain ⟨hb,hb'⟩ := cyclic_edge he i
  refine ⟨normal i+support i,fun j hij => ?_⟩
  rw [show pairQ (normal i+support i) (point j-point i) =
      pairQ (normal i) (point j-point i) + pairQ (support i) (point j-point i) by
    simp [pairQ,Fin.sum_univ_two]; ring]
  by_cases hj : j=prev i
  · have hk : j ≠ go i 1 := by
      intro hk
      exact next_irrev hn (next_iff.mpr hk) (by rw [hj]; exact prev_next i)
    rw [hj,ha,zero_add,← hj]
    exact hb' _ hij.symm hk
  · have ht := ha' j hij.symm hj
    by_cases hk : j=go i 1
    · rw [hk,hb,add_zero,← hk]; exact ht
    · exact add_pos ht (hb' _ hij.symm hk)

theorem point_injective (hn : 2 < n) (he : 2 ∣ n) :
    Function.Injective (point (n := n)) := by
  intro i j h
  by_contra h'
  obtain ⟨f,hf⟩ := strict_support hn he i
  have hh := hf j h'
  simp [h,pairQ] at hh

theorem collinear {u v : QVec 2} (hu : u ≠ 0) (h : u 0*v 1=u 1*v 0) :
    ∃ a : ℚ, v = a • u := by
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro h₁
      apply hu; ext i; fin_cases i
      · exact h₀
      · exact h₁
    have hv : v 0 = 0 := (mul_eq_zero.mp (by rw [← h,h₀,zero_mul] : u 1*v 0=0)).resolve_left h₁
    refine ⟨v 1/u 1,?_⟩
    ext i; fin_cases i <;> simp [hv,h₀,h₁]
  · refine ⟨v 0/u 0,?_⟩
    ext i; fin_cases i
    · exact (div_mul_cancel₀ _ h₀).symm
    · change v 1 = v 0/u 0*u 1
      field_simp; linear_combination h

theorem pair_scale (f u v : QVec 2) (a : ℚ) (h : v = a • u) :
    pairQ f v = a*pairQ f u := by
  rw [h]; simp [pairQ,Fin.sum_univ_two]; ring

theorem noncollinear (hn : 2 < n) (he : 2 ∣ n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (point j-point i) 0 * (point k-point i) 1 ≠ (point j-point i) 1 * (point k-point i) 0 := by
  intro h
  obtain ⟨a,ha⟩ := collinear (sub_ne_zero.mpr ((point_injective hn he).ne hij.symm)) h
  obtain ⟨f,hf⟩ := strict_support hn he i
  obtain ⟨g,hg⟩ := strict_support hn he j
  obtain ⟨l,hl⟩ := strict_support hn he k
  have h₀ := hf k hik
  rw [pair_scale _ _ _ _ ha] at h₀
  have hp : 0 < a := pos_of_mul_pos_left h₀ (hf j hij).le
  have h₁ := hg k hjk
  have hj : point k-point j=(1-a) • (point i-point j) := by
    rw [← sub_add_cancel (point k) (point i),ha]; module
  rw [pair_scale _ _ _ _ hj] at h₁
  have hq : 0 < 1-a := pos_of_mul_pos_left h₁ (hg i hij.symm).le
  have h₂ := hl i hik.symm
  have h₃ := hl j hjk.symm
  have hk : point i-point k=(-a) • (point j-point i) := by rw [neg_smul,← ha,neg_sub]
  have hj' : point j-point k=(1-a) • (point j-point i) := by
    rw [← sub_add_cancel (point k) (point i),ha]; module
  rw [pair_scale _ _ _ _ hk] at h₂
  rw [pair_scale _ _ _ _ hj'] at h₃
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (pos_of_mul_pos_right h₃ hq.le)).not_ge h₂.le

end PolyCircuit
end OpenLoop
end
