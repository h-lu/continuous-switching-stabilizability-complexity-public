module

public import OpenSwitch.Proofs.PolygonPrograms

/-!
Realize a varying shear by a fixed number of boosts and control their entries explicitly.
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

def middle (x : ℚ) := actQ (square (1+2*x^2) (-x) (1/2))
def lastShear (x : ℚ) := actQ (square 1 (2*x) (1+4*x^2))
def trio (x : ℚ) := [actQ (square 1 0 2),middle x,lastShear x]

theorem trio_prod (x : ℚ) : (trio x).prod = actQ (shear x) := by
  rw [shear_decomp,actQ_mul,actQ_mul]; simp [trio,middle,lastShear,mul_assoc]

theorem trio_ok {x : ℚ} (hx : x ≠ 0) (M : RatMat 3) (hm : M ∈ trio x) : IsBoost M := by
  simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact nonscalar (by norm_num) (.inl (by norm_num))
  · exact nonscalar (by nlinarith) (.inr (neg_ne_zero.mpr hx))
  · exact nonscalar (by nlinarith) (.inr (mul_ne_zero (by norm_num) hx))

def moving (D t : ℚ) : LetterBlock :=
  ⟨(trio (-t)).reverse,axisBoost 2 ![1,0],axisBoost (2/D) ![1,0],axisBoost 2 ![-1,0]::(trio t).reverse⟩

theorem moving_size (D t : ℚ) : blockSize (moving D t) ≤ 22 := by
  simp [blockSize,moving,trio]

theorem shear_conj (D z t : ℚ) (h : t*(D-1) = z) :
    shear t * diagD D * shear (-t) = affineLetter D z := by
  rw [← h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear,diagD,square,affineLetter,Matrix.mul_apply,Fin.sum_univ_two]; ring

theorem shear_inv (t : ℚ) : shear t * shear (-t) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shear,Matrix.mul_apply,Fin.sum_univ_two]

theorem moving_ok (hd : 0 < D) (hu : D < 1) {t z : ℚ} (ht : t ≠ 0) (he : t*(D-1) = z) :
    BlockFor (affineLetter D z) (moving D t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro B h
    simp only [moving,List.mem_append,List.mem_reverse,List.mem_cons] at h
    rcases h with h|rfl|h
    · exact trio_ok (neg_ne_zero.mpr ht) _ h
    · apply axis_isBoost (by norm_num); apply unit_of_sq; norm_num [asReal]
    · exact trio_ok ht _ h
  · obtain ⟨α,hα,h₁⟩ := positive_axis (by norm_num : (1:ℚ)<2)
    obtain ⟨β,hβ,h₂⟩ := positive_axis (show 1 < 2/D by rw [lt_div_iff₀ hd]; linarith)
    exact ⟨α,β,hα,hβ,h₁,h₂⟩
  · simp only [moving,List.reverse_cons,List.reverse_reverse,List.prod_append,trio_prod,List.prod_singleton]
    rw [mul_assoc (actQ _),axis_inverse (by norm_num),mul_one,← actQ_mul,shear_inv,actQ_one]
  · apply (actQ_eq_iff _).mpr
    simp only [moving,List.reverse_cons,List.reverse_reverse,List.prod_append,trio_prod,List.prod_singleton]
    rw [mul_assoc (actQ _),axis_take hd,← actQ_mul,← actQ_mul,shear_conj _ _ _ he]

theorem middle_entry (x : ℚ) : middle x 0 0 = (1+2*x^2)^2+2*x^2+1/4 := by
  simp [middle,actQ,quad,square]; ring

theorem last_entry (x : ℚ) : lastShear x 0 0 = (1+8*x^2+(1+4*x^2)^2)/2 := by
  have hh : (square 1 (2*x) (1+4*x^2)).det = 1 := by simp [square,Matrix.det_fin_two];ring
  simp [lastShear,actQ,hh,quad,square]; ring

end PolyCircuit
end OpenLoop
end
