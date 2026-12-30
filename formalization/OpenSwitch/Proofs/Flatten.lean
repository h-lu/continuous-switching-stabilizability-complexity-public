module

public import OpenSwitch.Proofs.Combinators
/-! Inlining a diagram preserves complete runs and all reachable prefixes. -/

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

structure Flat (A : Type) where
  Q : Type
  I : Type
  [fq : Finite Q]
  [fi : Finite I]
  start : Q
  stop : Q
  src : I → Q
  dst : I → Q
  label : I → Option A

attribute [instance] Flat.fq Flat.fi

namespace Flat

variable {step : A → Rel X} {C : Code A}

def action (step : A → Rel X) (a : Option A) : Rel X := a.elim Eq step

def Walk (F : Flat A) (step : A → Rel X) :=
  Path F.src F.dst (fun i => action step (F.label i))

structure Realizes (F : Flat A) (step : A → Rel X) (C : Code A) : Prop where
  run : ∀ x y, Walk F step F.start F.stop x y ↔ Code.Run step C x y
  safe : ∀ good x, Code.Safe step good C x →
    ∀ q y, Walk F step F.start q x y → good y
  all : ∀ P, Code.All P C → ∀ i a, F.label i = some a → P a

def single (op : Option A) : Flat A where
  Q := Bool
  I := Unit
  start := false
  stop := true
  src := fun _ => false
  dst := fun _ => true
  label := fun _ => op

theorem single_inv {op : Option A} {x y : X} {q : Bool}
    (h : (single op).Walk step false q x y) : if q then action step op x y else x = y := by
  exact Path.inv (J := fun (q : Bool) y => if q then action step op x y else x = y) h rfl
    fun _ u _ hu hv => (show x = u from hu).symm ▸ hv

theorem single_real (op : Option A) : Realizes (single op) step (op.elim Code.skip Code.atom) := by
  constructor
  · intro x y
    have he : Code.Run step (op.elim Code.skip Code.atom) = action step op := by cases op <;> rfl
    rw [he]
    exact ⟨fun h => single_inv (q := true) (op := op) h,fun h => Path.one
      (src := (single op).src) (dst := (single op).dst)
      (R := fun i => action step ((single op).label i)) () h⟩
  · intro good x hx q y hy
    cases q
    · have he : x = y := single_inv (step := step) (op := op) (q := false) hy
      exact he ▸ hx.start
    · apply hx.out
      have he : action step op x y := single_inv (op := op) (q := true) hy
      cases op <;> exact he
  · intro P hc _ a ha
    change op = some a at ha
    subst op
    exact hc

variable [Finite Q] [Finite I] (s t : Q) (src dst : I → Q) (F : I → Flat A)
abbrev V (Q : Type) (F : I → Flat A) := Q ⊕ Σ i, (F i).Q
abbrev E (F : I → Flat A) := (I ⊕ I) ⊕ Σ i, (F i).I

def glue : Flat A where
  Q := V Q F
  I := E F
  start := .inl s
  stop := .inl t
  src
    | .inl (.inl i) => .inl (src i)
    | .inl (.inr i) => .inr ⟨i,(F i).stop⟩
    | .inr ⟨i,j⟩ => .inr ⟨i,(F i).src j⟩
  dst
    | .inl (.inl i) => .inr ⟨i,(F i).start⟩
    | .inl (.inr i) => .inl (dst i)
    | .inr ⟨i,j⟩ => .inr ⟨i,(F i).dst j⟩
  label
    | .inl _ => none
    | .inr ⟨i,j⟩ => (F i).label j

theorem lift (i : I) {x y : X} (h : (F i).Walk step (F i).start (F i).stop x y) :
    (glue s t src dst F).Walk step (.inl (src i)) (.inl (dst i)) x y := by
  let G := glue s t src dst F
  have left : G.Walk step (.inl (src i)) (.inr ⟨i,(F i).start⟩) x x :=
    ReflTransGen.single ⟨.inl (.inl i),rfl,rfl,rfl⟩
  have right : G.Walk step (.inr ⟨i,(F i).stop⟩) (.inl (dst i)) y y :=
    ReflTransGen.single ⟨.inl (.inr i),rfl,rfl,rfl⟩
  have mid := Path.inv (J := fun q z => G.Walk step (.inl (src i)) (.inr ⟨i,q⟩) x z)
    h left (fun j _ _ h' hj => ReflTransGen.tail h' ⟨.inr ⟨i,j⟩,rfl,rfl,hj⟩)
  exact Path.trans mid right

variable {s t src dst F} {f : I → Code A}

def checkpoint (step : A → Rel X) (src dst : I → Q) (s : Q) (F : I → Flat A)
    (f : I → Code A) (x : X) : V Q F → X → Prop
  | .inl q, y => Path src dst (fun i => Code.Run step (f i)) s q x y
  | .inr ⟨i,q⟩, y => ∃ z, Path src dst (fun i => Code.Run step (f i)) s (src i) x z ∧
      (F i).Walk step (F i).start q z y

theorem prefix_of_walk (hf : ∀ i, Realizes (F i) step (f i)) {q : V Q F} {x y}
    (h : (glue s t src dst F).Walk step (.inl s) q x y) :
    checkpoint step src dst s F f x q y := by
  apply Path.inv (J := checkpoint step src dst s F f x) h (show Path _ _ _ _ _ _ _ from .refl)
  rintro ((i|i)|⟨i,j⟩) u v hu hv
  · change u = v at hv
    subst v
    exact ⟨u,hu,ReflTransGen.refl⟩
  · change u = v at hv
    subst v
    obtain ⟨z,hz,he⟩ := hu
    exact hz.trans (Path.one i (((hf i).run z u).mp he))
  · obtain ⟨z,hz,he⟩ := hu
    exact ⟨z,hz,ReflTransGen.tail he ⟨j,rfl,rfl,hv⟩⟩

theorem glue_real (s t : Q) (src dst : I → Q) (hf : ∀ i, Realizes (F i) step (f i)) :
    Realizes (glue s t src dst F) step (.net s t src dst f) := by
  constructor
  · intro x y
    refine ⟨fun h => prefix_of_walk (q := Sum.inl t) (s := s) (t := t)
      (src := src) (dst := dst) (x := x) hf h,fun h => ?_⟩
    exact Path.inv (J := fun q y => (glue s t src dst F).Walk step (.inl s) (.inl q) x y)
      (src := src) (dst := dst) (R := fun i => Code.Run step (f i)) h ReflTransGen.refl
      fun i _ _ h' hi => Path.trans h' (lift s t src dst F i (((hf i).run _ _).mpr hi))
  · intro good x hx q y hy
    have h := prefix_of_walk (s := s) (t := t) (src := src) (dst := dst) hf hy
    change V Q F at q
    cases q with
    | inl q =>
      have hx' : Code.Safe step good (.net s q src dst f) x := hx
      exact hx'.out h
    | inr p =>
      obtain ⟨i,q⟩ := p
      obtain ⟨z,hz,he⟩ := h
      exact (hf i).safe _ _ (hx.2 i z hz) q _ he
  · intro P h i a ha
    rcases i with (_|⟨i,j⟩)
    · contradiction
    · exact (hf i).all _ (h i) j a ha

theorem flatten (C : Code A) (step : A → Rel X) : ∃ F : Flat A, F.Realizes step C := by
  induction C with
  | skip => exact ⟨_,single_real none⟩
  | atom a => exact ⟨_,single_real (some a)⟩
  | net s t src dst f ih =>
    choose F hf using ih
    exact ⟨_,glue_real s t src dst hf⟩

end Flat

end GraphCode
end OpenLoop
end
