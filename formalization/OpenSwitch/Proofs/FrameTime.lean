module

public import OpenSwitch.Proofs.BinaryGcd

/-!
Parse length-delimited binary frames and recover the original input in polynomial time.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

theorem unbits_size (s : Bits) : (unbits s).size ≤ s.length := by
  induction s with
  | nil => exact le_refl _
  | cons a s h => exact (size_bit (unbits s) a).trans (Nat.succ_le_succ h)

theorem unbits_end (s : Bits) (j : ℕ) (h : j < s.length) :
    unbits (s.drop (s.length-(j+1))) =
      Nat.bit s[s.length-(j+1)] (unbits (s.drop (s.length-j))) := by
  let k := s.length-(j+1)
  have he : s.length-(j+1) = k := rfl
  have hl : k < s.length := by omega
  rw [show s.length-j = k+1 by omega, List.drop_eq_getElem_cons hl]
  rfl

namespace Works
variable {l : ι → Bits}
theorem unbits (h : Works c l) : Bin c fun i => OpenLoop.unbits (l i) := by
  let a := fun i j => OpenLoop.unbits ((l i).drop ((l i).length-j))
  suffices hw : Bin c (fun i => a i (l i).length) by simpa [a] using hw
  refine Bin.iterate a h.length (by simp [a]; exact Bin.const _) h.length.bound
    (fun _ _ _ => (unbits_size _).trans (by simp)) ?_
  intro d hd hj ha
  have hx := h.along Sigma.fst hd
  have hk := hx.length.minus hj.succ
  refine (ha.bit (hx.get hk ?_)).eq fun z => (unbits_end _ _ z.2.isLt).symm
  intro z
  have hz : z.2.val < (l z.1).length := z.2.isLt
  omega

theorem ones (h : Works c l) : Works c fun i => (l i).takeWhile id := by
  let a (i : ι) (j : ℕ) := ((l i).take j).takeWhile id
  suffices hw : Works c (fun i => a i (l i).length) by simpa [a] using hw
  refine iterate a h.length (by simp [a]; exact const []) h.size ?_ ?_
  · intro i j _
    have hh := wt_append (a i j) (((l i).take j).dropWhile id)
    simp only [a,List.takeWhile_append_dropWhile] at hh
    apply le_trans _ (wt_take (l i) j)
    rw [hh]
    exact Nat.le_add_right ..
  · intro d hd hj ha
    have hx := h.along Sigma.fst hd
    have hw := hx.take hj
    have hb := hx.get hj (fun z => z.2.isLt)
    refine ((ha.length.same hw.length).ite (hw.append (hb.cond (const [true]) (const [])))
      ha).eq fun z => ?_
    simp only [a,List.take_succ_eq_append_getElem z.2.isLt,List.takeWhile_append]
    cases (l z.1)[z.2.val]'z.2.isLt <;> simp

theorem prefixLength (h : Works c l) : Works c fun i => ((l i).takeWhile id).length :=
  h.ones.length
theorem unframe (h : Works c l) :
    Works c fun i => ((l i).drop (((l i).takeWhile id).length+1)).take
      ((l i).takeWhile id).length := (h.drop h.prefixLength.succ).take h.prefixLength
theorem afterFrame (h : Works c l) : Works c fun i => (readNat (l i)).2 :=
  (h.drop h.prefixLength.succ).drop h.prefixLength
theorem readBin (h : Works c l) : Bin c fun i => (readNat (l i)).1 := h.unframe.unbits

end Works

theorem unframe_id (s v : Bits) :
    let l := frame s ++ v
    ((l.drop ((l.takeWhile id).length+1)).take (l.takeWhile id).length, (readNat l).2) = (s,v) := by
  intro l
  have hl : l.takeWhile id = List.replicate s.length true := by
    simp only [l,frame,List.append_assoc]
    rw [List.takeWhile_append_of_pos (by simp)]
    simp
  have hr : l.drop (s.length+1) = s ++ v := by
    simp only [l,frame,List.append_assoc]
    have he := List.drop_left (l₁ := List.replicate s.length true) (l₂ := [false] ++ (s ++ v))
    rw [List.length_replicate] at he
    rw [← List.drop_drop,he]
    rfl
  simp [readNat,hl,hr]

end OpenLoop.Timed
end
