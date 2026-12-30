module

public import OpenSwitch.Proofs.SuffixMemo

/-!
Decode a prefix uniquely and control the stored result, including the fallback for invalid
inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

namespace Memo

def Unique (α : Type) [Glyph α] := ∀ (x y : α) (s t : Bits),
  write x ++ s = write y ++ t → x = y ∧ s = t

def decode (a : α) (s : Bits) : α × Bits :=
  if h : ∃ y : α × Bits, write y.1 ++ y.2 = s then h.choose else (a,[])

theorem correct (hu : Unique α) (a x : α) (s : Bits) :
    decode a (write x ++ s) = (x,s) := by
  have h : ∃ y : α × Bits, write y.1 ++ y.2 = write x ++ s := ⟨(x,s),rfl⟩
  rw [decode,dite_eq_left h]
  obtain ⟨h1,h2⟩ := hu _ _ _ _ h.choose_spec
  exact Prod.ext h1 h2

def select (s : Bits) (a b : α × Bits) := if write a.1 ++ a.2 = s then a else b

theorem selection (hu : Unique α) (a : α) (s : Bits) (l : List (α × Bits))
    (h : ∀ x v, write x ++ v = s → (x,v) ∈ l) :
    l.foldr (select s) (a,[]) = decode a s := by
  induction l with
  | nil =>
    have hh : ¬ ∃ y : α × Bits, write y.1 ++ y.2 = s := by
      rintro ⟨⟨x,v⟩,he⟩
      exact List.not_mem_nil (h x v he)
    simp [decode,hh]
  | cons y l ih =>
    rw [List.foldr_cons,select]
    split
    · next he => rw [← he,correct hu]
    · next he =>
      refine ih fun x v e => ?_
      rcases List.mem_cons.mp (h x v e) with h|h
      · exact (he (h ▸ e)).elim
      · exact h

def Sized (f : α → β) := Small (fun a => weight a) (fun a => weight (f a))

theorem decoded_size (a : α) {F : α → β} (h : Sized F) :
    Small (fun s : Bits => s.length) (fun s => weight (decode a s,F (decode a s).1)) := by
  have h₁ : Small (fun s : Bits => s.length) (fun s => weight (decode a s).1) := by
    refine ((Small.const (weight a)).add (Small.refl _)).mono fun s => ?_
    unfold decode; split
    · next h =>
      have he := congrArg List.length h.choose_spec
      rw [List.length_append] at he
      unfold weight; omega
    · exact Nat.le_add_right .. 
  have h₂ : Small (fun s : Bits => s.length) (fun s => weight (decode a s).2) := by
    refine ((Small.const 3).mul (Small.refl _)).mono fun s => ?_
    rw [wt_bits]; apply Nat.mul_le_mul_left
    unfold decode; split
    · next h =>
      have he := congrArg List.length h.choose_spec
      rw [List.length_append] at he
      omega
    · exact Nat.zero_le _
  have h₃ := h₁.trans (h.sub (fun s => (decode a s).1))
  have h₄ := (((Small.const 2).mul h₁).add (Small.const 1)).add h₂
  refine (((Small.const 2).mul h₄).add (Small.const 1)).add h₃ |>.mono ?_
  intro s
  generalize decode a s = p
  cases p; simp

abbrev Info (c : ι → Bits) (F : α → β) (r : ι → α × Bits) :=
  Data c (fun x => F x.1) r
variable {r v : ι → α × Bits} {F : α → β} {s : ι → Bits}
theorem Data.const (F : α → β) (x : α) : Data c F (fun _ => x) :=
  ⟨Works.const _,Works.const _⟩

theorem Data.fallback (hr : Info c F r) (hs : Works c s) (hv : Info c F v) :
    Info c F fun i => select (s i) (r i) (v i) := by
  have hw := (hr.1.fst.fast.unpack.append hr.1.snd).sameBits hs
  exact ⟨hw.ite hr.1 hv.1,(hw.ite hr.2 hv.2).eq fun i => by simp only [select]; split <;> rfl⟩
theorem Data.eq (hr : Data c F f) (he : ∀ i, f i = g i) : Data c F g := funext he ▸ hr

theorem Data.node {u : ι → Bits} (h : Works c f) (hf : Works c fun i => F (f i)) (k : Works c u) :
    Info c F fun i => (f i,u i) := ⟨h.pair k,hf⟩
end Memo

end OpenLoop.Timed
end
