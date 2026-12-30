module

public import OpenSwitch.Proofs.Gaussian

/-!
Use a common sequence of boosts with a single optional edge for either the identity or the
given action.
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

theorem axis_inverse (he : 0 < E) :
    axisBoost E ![-1,0] * axisBoost E ![1,0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisBoost,Matrix.mul_apply,Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem axis_inverse' (he : 0 < E) :
    axisBoost E ![0,-1] * axisBoost E ![0,1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisBoost,Matrix.mul_apply,Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem axis_take (hd : 0 < D) :
    axisBoost 2 ![-1,0] * axisBoost (2/D) ![1,0] = actQ (diagD D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axisBoost,Matrix.mul_apply,Fin.sum_univ_three,diagD,actQ,quad,square,Matrix.det_fin_two] <;>
    field_simp <;> ring

theorem positive_axis (he : 1 < E) :
    ∃ a : ℝ, 0 < a ∧ realMat (axisBoost E ![1,0]) = boost ![1,0] a := by
  refine ⟨_,Real.log_pos (by exact_mod_cast he : 1 < (E:ℝ)),?_⟩
  rw [axis_eq (by linarith)]
  congr 1; ext i; fin_cases i <;> simp [asReal]

def blockSize (b : LetterBlock) := b.before.length+b.after.length+1

theorem block_exists (hd : 0 < D) (he : D < 1) (hs : PlanarSpectrum M D) :
    ∃ b, BlockFor M b ∧ blockSize b ≤ 22 := by
  obtain ⟨A,hA,ha⟩ := positive_frame he hs
  obtain ⟨l,hl,hl',hl''⟩ := factors hA
  have ht : 0 < A⁻¹.det := by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_pos.mpr hA
  obtain ⟨r,hr,hr',hr''⟩ := factors ht
  let neg := axisBoost 2 ![-1,0]
  let pos := axisBoost 2 ![1,0]
  let take := axisBoost (2/D) ![1,0]
  let b : LetterBlock := ⟨r.reverse,pos,take,neg::l.reverse⟩
  refine ⟨b,⟨?_,?_,?_,?_⟩,?_⟩
  · intro H h
    simp only [b,List.mem_append,List.mem_cons,List.mem_reverse] at h
    rcases h with h|rfl|h
    · exact hr' _ h
    · apply axis_isBoost (by norm_num)
      apply unit_of_sq; norm_num [asReal]
    · exact hl' _ h
  · obtain ⟨α,hα,h₁⟩ := positive_axis (by norm_num : (1:ℚ)<2)
    obtain ⟨β,hβ,h₂⟩ := positive_axis (show 1 < 2/D by rw [lt_div_iff₀ hd]; linarith)
    exact ⟨α,β,hα,hβ,h₁,h₂⟩
  · simp only [b,List.reverse_cons,List.reverse_reverse,List.prod_append,hl'',hr'',List.prod_singleton]
    rw [mul_assoc (actQ A) neg pos,show neg*pos=1 from axis_inverse (by norm_num),mul_one,
      ← actQ_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.ne'),actQ_one]
  · apply (actQ_eq_iff _).mpr
    simp only [b,List.reverse_cons,List.reverse_reverse,List.prod_append,hl'',hr'',List.prod_singleton]
    rw [mul_assoc (actQ A) neg take,show neg*take=actQ (diagD D) from axis_take hd,
      ← actQ_mul,← actQ_mul,← ha]
  · simp only [blockSize,b,List.length_reverse,List.length_cons]
    omega

theorem optional (hd : 0 < D) (he : D < 1) (hs : PlanarSpectrum M D) :
    OptionalEdge M 22 := by
  obtain ⟨b,hb,hl⟩ := block_exists hd he hs
  exact ⟨b.before,b.after,b.skipOp,b.takeOp,hl,hb⟩

end PolyCircuit
end OpenLoop
end
