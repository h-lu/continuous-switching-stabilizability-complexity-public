module

public import OpenSwitch.Proofs.SyntaxTime

/-!
Reserve disjoint variable slots and implement finite sums and conjunctions in the existential
language.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace ExactReal
open Timed

def total {n : ℕ} (f : Fin n → ExprR) :=
  (List.ofFn f).foldl ExprR.add (.integer 0)
def every {n : ℕ} (f : Fin n → FormR) :=
  (List.ofFn f).foldl FormR.conj (.eq (.integer 0) (.integer 0))

@[simp] theorem val_total (x : ℕ → ℝ) (f : Fin n → ExprR) :
    valueR x (total f) = ∑ i, valueR x (f i) := by
  have h (l : List ExprR) (e : ExprR) :
      valueR x (l.foldl ExprR.add e) = valueR x e + (l.map (valueR x)).sum := by
    induction l generalizing e <;> simp [*,valueR,add_assoc]
  simp [total,h,valueR,List.map_ofFn,Function.comp_def,List.sum_ofFn]

@[simp] theorem holds_every (x : ℕ → ℝ) (f : Fin n → FormR) :
    holdsR x (every f) ↔ ∀ i, holdsR x (f i) := by
  have h (l : List FormR) (e : FormR) :
      holdsR x (l.foldl FormR.conj e) ↔ holdsR x e ∧ ∀ a ∈ l, holdsR x a := by
    induction l generalizing e <;> simp [*,holdsR,and_assoc]
  simp [every,h,holdsR,List.mem_ofFn]

def subtract (x y : ExprR) : ExprR := .add x (.mul (.integer (-1)) y)
@[simp] theorem val_subtract (x : ℕ → ℝ) (a b : ExprR) :
    valueR x (subtract a b) = valueR x a - valueR x b := by
  simp [valueR,subtract,sub_eq_add_neg]

def position (k a b c : ℕ) := Nat.pair k (Nat.pair a (Nat.pair b c))
def slot (k a b c : ℕ) := ExprR.var (position k a b c)
def store (f : ℕ → ℕ → ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  f i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2.unpair.1 i.unpair.2.unpair.2.unpair.2
@[simp] theorem store_pos (f : ℕ → ℕ → ℕ → ℕ → ℝ) (k a b c : ℕ) :
    store f (position k a b c) = f k a b c := by simp [store,position]

end ExactReal

namespace Timed.Works
open ExactReal
variable {ι : Type} {c : ι → Bits} {n u v w : ι → ℕ}

theorem pairing (h : Works c u) (k : Works c v) :
    Works c fun i => Nat.pair (u i) (v i) :=
  (h.lt k).ite ((k.mul k).add h) (((h.mul h).add h).add k)

theorem slot (k : ℕ) (ha : Works c u) (hb : Works c v) (hc : Works c w) :
    Works c fun i => ExactReal.slot k (u i) (v i) (w i) :=
  ((const k).pairing (ha.pairing (hb.pairing hc))).atom

theorem subtract {a b : ι → ExprR} (h : Works c a) (k : Works c b) :
    Works c fun i => ExactReal.subtract (a i) (b i) :=
  h.plus ((const (.integer (-1))).times k)

theorem foldSyntax {α : Type} [Glyph α] {l : ι → List α} (h : Works c l)
    (F : α → α → α) (z : α) (k : ℕ)
    (he : ∀ a b, weight (F a b) ≤ weight a + weight b + k)
    (hf : ∀ {κ : Type} {d : κ → Bits} {a b : κ → α},
      Works d a → Works d b → Works d fun i => F (a i) (b i)) :
    Works c (fun i => (l i).foldl F z) := by
  have hs (l : List α) (x : α) :
      weight (l.foldl F x) ≤ weight x + weight l + k*l.length := by
    induction l generalizing x with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons,wt_cons,List.length_cons,Nat.mul_succ]
      specialize ih (F x a)
      have := he x a
      omega
  refine h.fold (fun _ => F) (const z) (((Small.const (weight z)).add h.size).add
    ((Small.const k).mul h.length.bound)) ?_ ?_
  · intro i j _
    exact (hs _ _).trans (Nat.add_le_add (Nat.add_le_add_left (wt_take ..) _)
      (Nat.mul_le_mul_left _ (by simp)))
  · exact fun _ _ ha hb => hf ha hb

theorem total {F : ∀ i, Fin (n i) → ExprR} (h : Works c n)
    (hk : ∀ (d : Stage n → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Works d (fun z => F z.1 z.2)) : Works c fun i => ExactReal.total (F i) := by
  refine (h.ofFn hk).foldSyntax ExprR.add (.integer 0) 2 ?_ plus
  intro a b
  change (termCode (.add a b)).length ≤ (termCode a).length + (termCode b).length + 2
  simp [termCode]

theorem every {F : ∀ i, Fin (n i) → FormR} (h : Works c n)
    (hk : ∀ (d : Stage n → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Works d (fun z => F z.1 z.2)) : Works c fun i => ExactReal.every (F i) := by
  refine (h.ofFn hk).foldSyntax FormR.conj (.eq (.integer 0) (.integer 0)) 3 ?_ both
  intro a b
  change (formulaCode (.conj a b)).length ≤ (formulaCode a).length + (formulaCode b).length + 3
  simp [formulaCode]
end Timed.Works

end OpenLoop
end
