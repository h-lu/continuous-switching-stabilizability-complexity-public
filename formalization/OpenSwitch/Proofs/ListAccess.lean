module

public import OpenSwitch.Proofs.Repeat

/-!
Access a list element or a sublist while bounding the weight of the representation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

theorem wt_drop (l : List α) (j : ℕ) : weight (l.drop j) ≤ weight l := by
  have h := wt_append (l.take j) (l.drop j)
  rw [List.take_append_drop] at h
  omega
theorem wt_take (l : List α) (j : ℕ) : weight (l.take j) ≤ weight l := by
  have h := wt_append (l.take j) (l.drop j)
  rw [List.take_append_drop] at h
  omega

theorem cons_write (l : List α) (hl : l ≠ []) :
    write l = join (write (l.head hl)) (write l.tail) := by
  cases l with
  | nil => contradiction
  | cons => rfl

namespace Works
variable {l : ι → List α}

theorem empty (h : Works c l) : Tests c fun i => l i = [] :=
  h.wt.isZero.iff fun i => by cases l i <;> simp

theorem head (h : Works c l) (hl : ∀ i, l i ≠ []) :
    Works c fun i => (l i).head (hl i) :=
  (h.fast.eq (fun i => cons_write _ (hl i))).left

theorem headD (h : Works c l) (a : Works c f) :
    Works c fun i => (l i).headD (f i) := by
  refine h.empty.branch ((a.sub Subtype.val).eq ?_) ?_
  · intro i; simp [i.2]
  exact ((h.sub Subtype.val).head (fun i => i.2)).eq fun i => by simp [List.head?_eq_some_head i.2]

theorem tail (h : Works c l) : Works c fun i => (l i).tail := by
  refine h.empty.branch ((const []).eq ?_) ?_
  · intro i; simp [i.2]
  exact ((h.fast.sub Subtype.val).eq (fun i => cons_write _ i.2)).right

theorem drop (h : Works c l) (hk : Works c u) : Works c fun i => (l i).drop (u i) := by
  refine iterate (fun i j => (l i).drop j) hk h h.size (fun _ _ _ => wt_drop ..) ?_
  intro d _ _ ha
  exact ha.tail.eq fun _ => List.tail_drop

theorem getD (h : Works c l) (hk : Works c u) (a : Works c f) :
    Works c fun i => (l i).getD (u i) (f i) :=
  ((h.drop hk).headD a).eq fun i => by simp [List.headD_eq_head?_getD,List.getD_eq_getElem?_getD]

theorem get (h : Works c l) (hk : Works c u) (hl : ∀ i, u i < (l i).length) :
    Works c fun i => (l i)[u i]'(hl i) :=
  ((h.drop hk).head (fun i => by simp [hl i])).eq fun _ => List.head_drop _

theorem length (h : Works c l) : Works c fun i => (l i).length := by
  suffices hv : Works c (fun i => min (weight (l i)) (l i).length) from
    hv.eq fun i => min_eq_right (wt_len _)
  refine iterate (fun i j => min j (l i).length) h.wt (by simp only [Nat.zero_min]; exact const 0)
    h.size (fun i j hj => by rw [wt_nat]; exact le_trans (min_le_left ..) hj) ?_
  intro d hd hj ha
  refine (((h.along Sigma.fst hd).drop hj).empty.ite ha hj.succ).eq fun z => ?_
  simp
  split <;> omega

theorem take (h : Works c l) (hk : Works c u) : Works c fun i => (l i).take (u i) := by
  refine iterate (fun i j => (l i).take j) hk (by simp; exact const [])
    h.size (fun _ _ _ => wt_take ..) ?_
  intro d hd hj ha
  have hl := h.along Sigma.fst hd
  refine (hj.lt hl.length).branch ?_ ?_
  · refine ((ha.sub Subtype.val).append
      (((hl.sub Subtype.val).get (hj.sub Subtype.val) fun i => i.2).singleton)).eq ?_
    exact fun i => (List.take_succ_eq_append_getElem i.2).symm
  · exact (ha.sub Subtype.val).eq fun i => by
      have hi := le_of_not_gt i.2
      rw [List.take_of_length_le hi,List.take_of_length_le (hi.trans (Nat.le_succ _))]

end Works

end OpenLoop.Timed
end
