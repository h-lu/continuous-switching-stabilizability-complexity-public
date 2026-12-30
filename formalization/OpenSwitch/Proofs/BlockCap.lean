module

public import OpenSwitch.Proofs.MovingBlock

/-!
Bound the boost entries and required gain from the sum of the costs of the available letter
blocks.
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

variable {x y : ℚ}

def choices (B : LetterBlock) := B.skipOp::B.takeOp::(B.before++B.after)
def bulk (B : LetterBlock) := ((choices B).map fun M => |M 0 0|).sum
def total (b : Fin m → LetterBlock) := ((List.ofFn b).map bulk).sum

theorem bulk_nn (B : LetterBlock) : 0 ≤ bulk B :=
  List.sum_nonneg fun _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact abs_nonneg _

theorem bulk_single {B : LetterBlock} {M : RatMat 3} (h : M ∈ choices B) :
    M 0 0 ≤ bulk B := by
  apply (le_abs_self _).trans
  refine List.single_le_sum ?_ _ (List.mem_map_of_mem h)
  rintro _ h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact abs_nonneg _

theorem total_single (b : Fin m → LetterBlock) (i : Fin m) : bulk (b i) ≤ total b := by
  refine List.single_le_sum ?_ _ (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩))
  rintro _ h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact bulk_nn _

theorem moving_bounds (hd : 0 < D) (hx : x^2 ≤ y^2) :
    bulk (moving D x) ≤ bulk (moving D y) ∧ fee (moving D y) ≤ fee (moving D x) := by
  have hm : middle x 0 0 ≤ middle y 0 0 := by rw [middle_entry,middle_entry]; gcongr
  have hl : lastShear x 0 0 ≤ lastShear y 0 0 := by rw [last_entry,last_entry]; gcongr
  have h₁ : 0 < middle x 0 0 := by rw [middle_entry]; positivity
  have h₂ : 0 < lastShear x 0 0 := by rw [last_entry]; positivity
  have h₃ : 0 < middle y 0 0 := h₁.trans_le hm
  have h₄ : 0 < lastShear y 0 0 := h₂.trans_le hl
  have mn (a) : middle (-a) 0 0 = middle a 0 0 := by rw [middle_entry,middle_entry,neg_sq]
  have ln (a) : lastShear (-a) 0 0 = lastShear a 0 0 := by rw [last_entry,last_entry,neg_sq]
  have ht : 0 < actQ (square 1 0 2) 0 0 := by norm_num [actQ,square,Matrix.det_fin_two,quad]
  have hu : 0 < axisBoost (2/D) ![1,0] 0 0 := by simp [axisBoost]; positivity
  have hv : 0 < axisBoost 2 ![-1,0] 0 0 := by norm_num [axisBoost]
  constructor
  · simp only [bulk,choices,moving,trio,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,mn,ln,
      abs_of_pos h₁,abs_of_pos h₂,abs_of_pos h₃,abs_of_pos h₄]
    gcongr
  · simp only [fee,moving,trio,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,toll,mn,ln]
    gcongr

theorem cover_app (b : Fin m → LetterBlock) (B : LetterBlock) :
    cover (appendMode b B) = cover b * fee B := by
  rw [cover,List.ofFn_succ',List.concat_eq_append]
  simp [cover]

theorem cover_pos {b : Fin m → LetterBlock} {A : Table m 2}
    (hb : ∀ i, BlockFor (A i) (b i)) : 0 < cover b := by
  refine List.prod_pos ?_
  intro a h
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hB
  exact (fee_ok (hb i)).1

theorem total_app (b : Fin m → LetterBlock) (B : LetterBlock) :
    total (appendMode b B) = total b + bulk B := by
  rw [total,List.ofFn_succ',List.concat_eq_append]
  simp [total]

theorem gain_bound {A : Table m 2} (b : Fin m → LetterBlock)
    (h : ∀ i, BlockFor (A i) (b i)) {G : ℕ} (hg : gainSize 0 b ≤ G) :
    1 < G ∧ Doubles A G := by
  obtain ⟨_,hh,hd⟩ := enough b h 0
  refine ⟨hh.trans_le hg,?_⟩
  intro p hs X hx
  obtain ⟨_,_,ht⟩ := lower_list b h (List.finRange m++List.finRange m)
  have hy := (ht p hs _ hx).1
  rw [actQ_eq] at hy
  have ht' := hd p hs X hx
  have hk : (gainSize 0 b:ℝ)^4 ≤ (G:ℝ)^4 := by gcongr
  dsimp only at ht' ⊢
  rw [least_smul (by positivity)] at ht' ⊢
  exact ⟨ht'.1.trans (mul_le_mul_of_nonneg_right hk (lor_time hy)),
    ht'.2.trans (mul_le_mul_of_nonneg_right hk (lor_iff.mp hy))⟩

end PolyCircuit
end OpenLoop
end
