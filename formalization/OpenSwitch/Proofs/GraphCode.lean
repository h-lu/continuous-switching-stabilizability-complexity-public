module

public import Statement
/-! Finite directed diagrams with an instruction diagram on each edge. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace GraphCode
open Relation
variable {A B X Y Q I : Type}

abbrev Rel (X : Type) := X → X → Prop

inductive Code (A : Type) : Type 1 where
  | atom (op : A)
  | skip
  | net {Q I : Type} [Finite Q] [Finite I] (start finish : Q)
      (src dst : I → Q) (part : I → Code A)

def Edge (src dst : I → Q) (R : I → Rel X) : Rel (Q × X) :=
  fun v w => ∃ i, v.1 = src i ∧ w.1 = dst i ∧ R i v.2 w.2

def Path (src dst : I → Q) (R : I → Rel X) (u v : Q) (x y : X) : Prop :=
  ReflTransGen (Edge src dst R) (u,x) (v,y)

variable {src dst : I → Q} {R : I → Rel X} {x y z : X} {s t u : Q}

theorem Path.refl : Path src dst R s s x x := ReflTransGen.refl

theorem Path.one (i : I) (h : R i x y) : Path src dst R (src i) (dst i) x y :=
  ReflTransGen.single ⟨i,rfl,rfl,h⟩

theorem Path.trans (h : Path src dst R s t x y) (h' : Path src dst R t u y z) :
    Path src dst R s u x z := ReflTransGen.trans h h'

theorem Path.inv {J : Q → X → Prop} (h : Path src dst R s t x y) (h₀ : J s x)
    (hs : ∀ i x y, J (src i) x → R i x y → J (dst i) y) : J t y := by
  suffices ∀ p, ReflTransGen (Edge src dst R) (s,x) p → J p.1 p.2 from this (t,y) h
  intro p hp
  induction hp with
  | refl => exact h₀
  | @tail a b _ hab ih =>
    obtain ⟨i,h₁,h₂,he⟩ := hab
    rw [h₁] at ih
    rw [h₂]
    exact hs i _ _ ih he

theorem Path.map {R' : I → Rel X} (h : Path src dst R s t x y)
    (he : ∀ i x y, R i x y → R' i x y) : Path src dst R' s t x y :=
  h.inv (J := fun j z => Path src dst R' s j x z) .refl fun i a b h' h'' =>
    h'.trans (.one i (he i a b h''))

theorem Path.reverse (h : Path src dst R s t x y) :
    Path dst src (fun i x y => R i y x) t s y x :=
  h.inv (J := fun j z => Path dst src (fun i x y => R i y x) j s z x) .refl
    fun i _ _ h' h'' => (Path.one (R := fun i a b => R i b a) i h'').trans h'

namespace Code

variable (step : A → Rel X) (good : X → Prop)

def Run : Code A → Rel X
  | .skip => Eq
  | .atom a => step a
  | @Code.net _ _ _ _ _ s t src dst f => Path src dst (fun i => Run (f i)) s t

def Safe : Code A → X → Prop
  | .skip => good
  | .atom a => fun x => good x ∧ ∀ y, step a x y → good y
  | @Code.net _ _ _ _ _ s _ src dst f => fun x => good x ∧
    ∀ i y, Path src dst (fun j => Run step (f j)) s (src i) x y → Safe (f i) y

def All (P : A → Prop) : Code A → Prop
  | .skip => True
  | .atom a => P a
  | @Code.net _ _ _ _ _ _ _ _ _ f => ∀ i, All P (f i)

def reverse : Code A → Code A
  | .skip => .skip
  | .atom a => .atom a
  | @Code.net _ _ _ _ _ s t src dst f => .net t s dst src (fun i => reverse (f i))

def bind (g : A → Code B) : Code A → Code B
  | .skip => .skip
  | .atom a => g a
  | @Code.net _ _ _ _ _ s t src dst f => .net s t src dst (fun i => bind g (f i))

variable {step good}

theorem Safe.start {c : Code A} (hs : Safe step good c x) : good x := by
  cases c with
  | skip => exact hs
  | atom => exact hs.1
  | net => exact hs.1

theorem Safe.out {c : Code A} (hs : Safe step good c x) (h : Run step c x y) : good y := by
  induction c generalizing x y with
  | skip => exact (show x = y from h) ▸ (show good x from hs)
  | atom => exact hs.2 _ h
  | net s t src dst f ih =>
    let R i := Run step (f i)
    exact Path.inv (J := fun j z => Path src dst R s j x z ∧ good z)
      (R := R) h ⟨.refl,hs.1⟩
      (fun i a b h' h'' => ⟨h'.1.trans (.one i h''),ih i (hs.2 i a h'.1) h''⟩) |>.2

theorem safe_true (c : Code A) (x : X) : Safe step (fun _ => True) c x := by
  induction c generalizing x with
  | skip => trivial
  | atom => exact ⟨trivial,fun _ _ => trivial⟩
  | net s t src dst f ih => exact ⟨trivial,fun i _ _ => ih i _⟩

theorem all_true (c : Code A) : All (fun _ => True) c := by
  induction c with
  | skip => trivial
  | atom => trivial
  | net s t src dst f ih => exact ih

theorem run_reverse (c : Code A) :
    Run step (reverse c) x y ↔ Run (fun a u v => step a v u) c y x := by
  induction c generalizing x y with
  | skip => exact eq_comm
  | atom => rfl
  | net s t src dst f ih =>
    simp only [reverse,Run]
    exact ⟨fun h => h.reverse.map (fun i _ _ h' => (ih i).mp h'),
      fun h => h.reverse.map (fun i _ _ h' => (ih i).mpr h')⟩

theorem run_bind (g : A → Code B) (T : B → Rel X) (c : Code A) :
    Run T (bind g c) = Run (fun a => Run T (g a)) c := by
  induction c with
  | skip => rfl
  | atom => rfl
  | net s t src dst f ih => simp only [bind,Run,ih]

theorem all_bind {P : B → Prop} {g : A → Code B} (c : Code A) (h : ∀ a, All P (g a)) :
    All P (bind g c) := by
  induction c with
  | skip => trivial
  | atom a => exact h a
  | net s t src dst f ih => exact ih

end Code

end GraphCode
end OpenLoop
end
