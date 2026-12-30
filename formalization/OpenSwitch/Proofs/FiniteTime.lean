module

public import OpenSwitch.Proofs.LanguageTime

/-!
Arithmetic on bounded indices, finite tests and access to the entries of an encoded graph.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

theorem Tests.forFinite {A : Type} [Finite A] {P : ι → A → Prop}
    (h : ∀ a, Tests c fun i => P i a) : Tests c fun i => ∀ a, P i a := by
  let _ := Fintype.ofFinite A
  suffices hv : ∀ s : Finset A, Tests c fun i => ∀ a ∈ s, P i a by simpa using hv Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact const True
  | @insert a s _ ih => simpa using (h a).and ih

theorem Tests.byFinite {A : Type} [Finite A] {P : ι → A → Prop} {r : ι → A}
    (hr : ∀ a, Tests c fun i => r i = a)
    (h : ∀ a, Tests c fun i => P i a) : Tests c fun i => P i (r i) :=
  (Tests.forFinite (P := fun i a => r i = a → P i a) (fun a => (hr a).imp (h a))).iff
    fun i => ⟨fun h => h _ rfl,by rintro hh _ rfl; exact hh⟩

theorem Works.div (h : Works c u) (l : Works c v) : Works c fun i => u i / v i :=
  ((h.bin.div l.bin).cap h).eq fun _ => min_eq_left (Nat.div_le_self ..)
theorem Works.mod (h : Works c u) (l : Works c v) : Works c fun i => u i % v i :=
  ((h.bin.mod l.bin).cap h).eq fun _ => min_eq_left (Nat.mod_le ..)

theorem Works.finDiv {n m : ι → ℕ} {x : ∀ i, Fin (n i*m i)}
    (h : Works c fun i => (x i).val) (l : Works c m) :
    Works c fun i => (finProdFinEquiv.symm (x i)).1.val := h.div l
theorem Works.finMod {n m : ι → ℕ} {x : ∀ i, Fin (n i*m i)}
    (h : Works c fun i => (x i).val) (l : Works c m) :
    Works c fun i => (finProdFinEquiv.symm (x i)).2.val := h.mod l

theorem Works.finEq {n : ι → ℕ} {x y : ∀ i, Fin (n i)}
    (h : Works c fun i => (x i).val) (l : Works c fun i => (y i).val) :
    Tests c fun i => x i = y i :=
  (h.same l).iff fun _ => Fin.ext_iff.symm

theorem Works.optionBit {l : ι → Bits} (h : Works c l) (j : Works c u) (b : Option Bool) :
    Tests c fun i => b = (l i)[u i]? := by
  cases b with
  | none => exact (h.length.le j).iff fun i => by simp
  | some b =>
    refine ((j.lt h.length).and ((h.getD j (const false)).sameBit (const b))).iff fun i => ?_
    by_cases hi : u i < (l i).length
    · simp [hi,eq_comm]
    · simp [hi]

variable {n : ι → ℕ} {G : ∀ i, Graph (n i)}

def graphBits {n : ℕ} (G : Graph n) := List.ofFn fun i => List.ofFn (G i)
def GraphTime (c : ι → Bits) {n : ι → ℕ} (G : ∀ i, Graph (n i)) :=
  Works c fun i => graphBits (G i)

namespace GraphTime
theorem bits (h : GraphTime c G) : Works c fun i => graphBits (G i) := h
theorem len (h : GraphTime c G) : Works c n := h.bits.length.eq fun _ => List.length_ofFn
theorem along (h : GraphTime c G) (r : κ → ι) {d : κ → Bits} (hc : Fast d (fun k => c (r k))) :
    GraphTime d (n := fun k => n (r k)) (fun k => G (r k)) := h.bits.along r hc
theorem get (h : GraphTime c G) {x y : ∀ i, Fin (n i)}
    (hx : Works c fun i => (x i).val) (hy : Works c fun i => (y i).val) :
    Works c fun i => G i (x i) (y i) :=
  ((h.bits.getD hx (Works.const [])).getD hy (Works.const false)).eq fun _ => by simp [graphBits]

theorem make (hn : Works c n)
    (h : ∀ {κ : Type} {e : κ → Bits} (r : κ → ι) (x y : ∀ i, Fin (n (r i))),
      Fast e (fun i => c (r i)) → Works e (fun i => (x i).val) → Works e (fun i => (y i).val) →
      Works e (fun i => G (r i) (x i) (y i))) : GraphTime c G := by
  refine hn.ofFn (w := fun i j => List.ofFn (G i j)) ?_
  intro d hd hx
  refine (hn.along Sigma.fst hd).ofFn (w := fun i : Stage n => G i.1 i.2) ?_
  intro e he hy
  exact h (e := e) (fun i => i.1.1) (fun i => i.1.2) (fun i => i.2)
    (he.trans (hd.sub Sigma.fst)) (hx.along Sigma.fst he) hy

theorem code (h : GraphTime c G) (j : Works c u) :
    Works c fun i => graphCode (G i) (u i) :=
  (h.len.natCode.append j.natCode).append h.bits.flatten
end GraphTime

end OpenLoop.Timed
end
