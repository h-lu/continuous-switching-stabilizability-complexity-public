module

public import OpenSwitch.Proofs.Stationary

/-!
Choose a stationary vector of minimal support and prove invertibility of its restricted linear
system.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace ArrowProof
variable {M : Mat n} {x : Vec n}

def restrictedRows (M : Mat n) (x : Vec n) : Mat n :=
  Matrix.of fun i j => if x i = 0 then unit i j else M i j

def rhs (x : Vec n) : Vec n := fun i => if x i = 0 then 0 else -1

theorem restricted_apply (M : Mat n) (x y : Vec n) (i : Fin n) :
    (restrictedRows M x).mulVec y i = if x i = 0 then y i else M.mulVec y i := by
  by_cases hi : x i = 0
  · simp [restrictedRows,hi,Matrix.mulVec,unit_dot]
  · simp [restrictedRows,hi,Matrix.mulVec]

theorem Stationary.solve (hx : Stationary M x) : (restrictedRows M x).mulVec x = rhs x := by
  funext i
  rw [restricted_apply,rhs]
  split
  · assumption
  · exact hx.2.2 i ‹_›

def active (x : Vec n) := Finset.univ.filter fun i => x i ≠ 0

theorem minimal {M : Mat n} (h : ∃ x, Stationary M x) :
    ∃ x, Stationary M x ∧ ∀ y, Stationary M y → (active x).card ≤ (active y).card := by
  have he : ∃ k : ℕ, ∃ x, Stationary M x ∧ (active x).card = k :=
    ⟨_,h.choose,h.choose_spec,rfl⟩
  obtain ⟨x,hx,heq⟩ := Nat.find_spec he
  exact ⟨x,hx,fun y hy => heq.trans_le (Nat.find_min' he ⟨y,hy,rfl⟩)⟩

theorem smaller (hx : Stationary M x) (v : Vec n) (h : (restrictedRows M x).mulVec v = 0)
    (k : Fin n) (hk : 0 < v k) :
    ∃ y, Stationary M y ∧ (active y).card < (active x).card := by
  have he (i : Fin n) := congrFun h i
  simp only [restricted_apply,Pi.zero_apply] at he
  have hz (i : Fin n) (hi : x i = 0) : v i = 0 := by simpa [hi] using he i
  have hxp (i : Fin n) (hi : 0 < v i) : 0 < x i :=
    lt_of_le_of_ne (hx.1 i) fun e => hi.ne' (hz i e.symm)
  let s := Finset.univ.filter fun i => 0 < v i
  obtain ⟨i,hi,hle⟩ := s.exists_min_image (fun i => x i / v i)
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  have hvi : 0 < v i := (Finset.mem_filter.mp hi).2
  let a := x i/v i
  let y := x - a • v
  have ha : 0 < a := div_pos (hxp i hvi) hvi
  have hy : ∀ j, 0 ≤ y j := by
    intro j
    change 0 ≤ x j - a*v j
    rw [sub_nonneg]
    by_cases hj : 0 < v j
    · exact (le_div_iff₀ hj).mp (hle j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hj)).trans (hx.1 j)
  have hxy (j : Fin n) (hj : x j = 0) : y j = 0 := by simp [y,hj,hz j hj]
  have hiy : y i = 0 := by simp [y,a,div_mul_cancel₀ _ hvi.ne']
  have hm : (restrictedRows M x).mulVec y = rhs x := by
    rw [show y = _ from rfl,Matrix.mulVec_sub,Matrix.mulVec_smul,h,hx.solve,smul_zero,sub_zero]
  have hny : y ≠ 0 := by
    intro e
    have hv := congrFun hm i
    simp [e,rhs,(hxp i hvi).ne'] at hv
  refine ⟨y,⟨hy,hny,fun j hj => ?_⟩,Finset.card_lt_card ?_⟩
  · have hj' : x j ≠ 0 := fun e => hj (hxy j e)
    simpa [restricted_apply,hj',rhs] using congrFun hm j
  · refine ⟨fun j hj => ?_,fun hs => ?_⟩
    · simp only [active,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
      exact mt (hxy j) hj
    · have hv : i ∈ active y := hs (by simp [active,(hxp i hvi).ne'])
      exact (Finset.mem_filter.mp hv).2 hiy

theorem nonsingular (h : ∃ x, Stationary M x) :
    ∃ x, Stationary M x ∧ (restrictedRows M x).det ≠ 0 := by
  obtain ⟨x,hx,hmin⟩ := minimal h
  refine ⟨x,hx,fun he => ?_⟩
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  have hno (w : Vec n) (hw : (restrictedRows M x).mulVec w = 0) (hp : 0 < w k) : False := by
    obtain ⟨y,hy,hl⟩ := smaller hx w hw k hp
    exact hl.not_ge (hmin y hy)
  rcases lt_or_gt_of_ne hk with hl|hr
  · exact hno (-v) (by rw [Matrix.mulVec_neg,he,neg_zero]) (neg_pos.mpr hl)
  · exact hno v he hr
end ArrowProof

end OpenLoop
end
