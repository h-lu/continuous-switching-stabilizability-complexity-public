module

public import OpenSwitch.Proofs.SyntaxTime

/-!
Store parser results for shorter suffixes and recover an earlier entry by its remaining length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

namespace Memo
def lastPart (s : Bits) (k : ℕ) := s.drop (s.length-k)
theorem part_suffix {s t : Bits} (h : t <:+ s) : lastPart s t.length = t := by
  obtain ⟨l,rfl⟩ := h
  simp [lastPart]

def Data (c : ι → Bits) (f : α → β) (r : ι → α) := Works c r ∧ Works c (fun i => f (r i))

def book (r : Bits → α) (s : Bits) (n : ℕ) :=
  (List.range n).map (fun j => r (lastPart s j))

omit [Glyph α] in
theorem book_succ (r : Bits → α) (s : Bits) (n : ℕ) :
    book r s (n+1) = book r s n ++ [r (lastPart s n)] := by
  simp [book,List.range_succ]

def earlier (r : Bits → α) (s : Bits) (n : ℕ) (a : α) (u : Bits) :=
  (book r s n).getD u.length a

omit [Glyph α] in
theorem earlier_eq (r : Bits → α) (s : Bits) (n : ℕ) (a : α) (u : Bits)
    (hu : u <:+ lastPart s n) (hl : u.length < (lastPart s n).length) :
    earlier r s n a u = r u := by
  have he := part_suffix (hu.trans (List.drop_suffix ..))
  have hi : u.length < n := by simp [lastPart] at hl; omega
  rw [earlier,List.getD_eq_getElem _ _ (by simp [book,hi])]
  simp [book,he]

theorem WorksBook (r : Bits → α) (a : α) (f : α → β)
    (hb : Small (fun s : Bits => s.length) (fun s => weight (r s,f (r s))))
    (step : ∀ {κ : Type} {d : κ → Bits} (s : κ → Bits) (g : κ → Bits → α),
      Works d s →
      (∀ i u, u <:+ s i → u.length < (s i).length → g i u = r u) →
      (∀ u : κ → Bits, Works d u → Data d f (fun i => g i (u i))) →
      Data d f (fun i => r (s i)))
    {s : ι → Bits} (hs : Works c s) : Data c f (fun i => r (s i)) := by
  let q (x : α) := (x,f x)
  let B (i : ι) (j : ℕ) := (book r (s i) j).map q
  obtain ⟨p,hp⟩ := hb
  have hsize := hs.length.succ.bound.mul
    (((Small.const 2).mul (hs.length.bound.eval p)).add (Small.const 1))
  have hv : Works c fun i => B i ((s i).length+1) := by
    refine Works.iterate B hs.length.succ (by simp [B,book]; exact Works.const []) hsize ?_ ?_
    · intro i j hj
      refine (wt_bound (l := B i j) (m := p.eval (s i).length) ?_).trans ?_
      · intro x hx
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp (show x ∈ (List.range j).map
          (q ∘ fun k => r (lastPart (s i) k)) by simpa [B,book] using hx)
        exact (hp _).trans (eval_le _ (by simp [lastPart]))
      · simp only [B,book,List.length_map,List.length_range]
        exact Nat.mul_le_mul_right _ hj
    · intro d hd hj ha
      have hw := hs.along Sigma.fst hd
      have hx := hw.drop (hw.length.minus hj)
      let g (i : Stage (fun i => (s i).length+1)) := earlier r (s i.1) i.2.val a
      have hu (u) (h : Works d u) : Data d f (fun i => g i (u i)) := by
        have hq := ha.getD h.length (Works.const (q a))
        have he : Works d fun i => q (g i (u i)) := hq.eq fun i => List.getD_map _ _ _
        exact ⟨he.fst,he.snd⟩
      obtain ⟨h₁,h₂⟩ := step _ g hx (fun i => earlier_eq r (s i.1) i.2.val a) hu
      refine (ha.append (h₁.pair h₂).singleton).eq fun i => ?_
      simp [B,book_succ,q,lastPart]
  have he := hv.getD hs.length (Works.const (q a))
  have ht : Works c fun i => q (r (s i)) := by
    refine he.eq fun i => ?_
    rw [List.getD_eq_getElem _ _ (by simp [B,book])]
    simp [B,book,lastPart]
  exact ⟨ht.fst,ht.snd⟩
end Memo

end OpenLoop.Timed
end
