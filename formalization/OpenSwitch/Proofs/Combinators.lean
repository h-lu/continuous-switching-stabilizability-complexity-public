module

public import OpenSwitch.Proofs.GraphCode
/-! Sequential composition, choice, and finite repetition of finite diagrams. -/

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

namespace Code

variable {step : A → Rel X} {good : X → Prop} {x y z : X} {a b c : Code A}

instance : Mul (Code A) := ⟨fun a b =>
  .net (none : Option Bool) (some true)
    (fun i : Bool => if i then some false else none)
    some (fun i => if i then b else a)⟩

def select [Finite I] (f : I → Code A) : Code A :=
  .net false true (fun _ => false) (fun _ => true) f

instance : Add (Code A) := ⟨fun a b => select (fun i : Bool => if i then b else a)⟩
instance : One (Code A) := ⟨skip⟩

def star (a : Code A) : Code A := .net () () (fun _ : Unit => ()) (fun _ => ()) (fun _ => a)
instance : Pow (Code A) ℕ := ⟨fun a n => Nat.rec 1 (fun _ c => a*c) n⟩
theorem power_succ (a : Code A) (n : ℕ) : a^(n+1) = a * a^n := rfl

@[simp] theorem run_one : Run step 1 x y ↔ x = y := Iff.rfl
@[simp] theorem run_atom {op : A} : Run step (.atom op) x y ↔ step op x y := Iff.rfl
@[simp] theorem run_skip : Run step .skip x y ↔ x = y := Iff.rfl
@[simp] theorem safe_one : Safe step good 1 x ↔ good x := Iff.rfl

def seqSrc (i : Bool) : Option Bool := if i then some false else none
def seqR (step : A → Rel X) (a b : Code A) (i : Bool) := Run step (if i then b else a)

def seqPost (step : A → Rel X) (a b : Code A) (x : X) (q : Option Bool) (y : X) :=
    match q with
    | none => x = y
    | some false => Run step a x y
    | some true => ∃ z, Run step a x z ∧ Run step b z y

theorem seq_inv {q : Option Bool} (h : Path seqSrc some (seqR step a b) none q x y) :
    seqPost step a b x q y := by
  apply h.inv (J := seqPost step a b x) rfl
  rintro (_|_) u v hu hv
  · exact (show x = u from hu).symm ▸ (show Run step a u v from hv)
  · exact ⟨u,hu,hv⟩

@[simp] theorem run_mul : Run step (a*b) x y ↔ ∃ z, Run step a x z ∧ Run step b z y := by
  change Path seqSrc some (seqR step a b) none (some true) x y ↔ _
  exact ⟨fun h => seq_inv h,fun ⟨_,h,g⟩ => (Path.one (src := seqSrc) (dst := some)
    (R := seqR step a b) false h).trans (Path.one true g)⟩

theorem Safe.mul (ha : Safe step good a x) (hb : ∀ y, Run step a x y → Safe step good b y) :
    Safe step good (a*b) x := by
  refine ⟨ha.start,?_⟩
  rintro (_|_) y h
  · have he : x = y := seq_inv (a := a) (b := b) (step := step) (q := none) (x := x) h
    exact he ▸ ha
  · exact hb _ (seq_inv (a := a) (b := b) (step := step) (q := some false) (x := x) h)

theorem select_inv {f : I → Code A} {q : Bool}
    (h : Path (fun _ => false) (fun _ => true) (fun i => Run step (f i)) false q x y) :
    if q then ∃ i, Run step (f i) x y else x = y := by
  apply h.inv (J := fun q y => if q then ∃ i, Run step (f i) x y else x = y) rfl
  intro i u v hu hv
  exact ⟨i,(show x = u from hu).symm ▸ hv⟩

@[simp] theorem run_select [Finite I] {f : I → Code A} :
    Run step (select f) x y ↔ ∃ i, Run step (f i) x y := by
  refine ⟨fun h => select_inv (q := true) (x := x) (y := y) (f := f) (step := step) h,?_⟩
  rintro ⟨i,h⟩
  exact Path.one (src := fun _ => false) (dst := fun _ => true)
    (R := fun i => Run step (f i)) i h

theorem Safe.select [Finite I] {f : I → Code A} (hx : good x)
    (h : ∀ i, Safe step good (f i) x) : Safe step good (select f) x := by
  refine ⟨hx,fun i y h' => ?_⟩
  have he : x = y := select_inv (q := false) (x := x) (y := y) (f := f) (step := step) h'
  exact he ▸ h i

@[simp] theorem run_add : Run step (a+b) x y ↔ Run step a x y ∨ Run step b x y := by
  simp only [show a+b = select (fun i : Bool => if i then b else a) from rfl,run_select]
  simp

theorem Safe.add (ha : Safe step good a x) (hb : Safe step good b x) :
    Safe step good (a+b) x :=
  Safe.select (f := fun i : Bool => if i then b else a) ha.start (by
    rintro (_|_); exact ha; exact hb)

@[simp] theorem run_star : Run step (star a) x y ↔ ReflTransGen (Run step a) x y := by
  change Path (fun _ : Unit => ()) (fun _ => ()) (fun _ => Run step a) () () x y ↔ _
  constructor
  · intro h
    exact h.inv (J := fun _ y => ReflTransGen (Run step a) x y) .refl
      (fun _ _ _ h' he => h'.tail he)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans (Path.one () h)

theorem Safe.star (hx : good x)
    (h : ∀ y, ReflTransGen (Run step a) x y → Safe step good a y) :
    Safe step good (star a) x :=
  ⟨hx,fun _ y h' => h y (run_star.mp h')⟩

end Code

end GraphCode
end OpenLoop
end
