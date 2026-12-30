module

public import OpenSwitch.Proofs.Flatten
/-! Removing silent edges. The only extra final vertex has no exits. -/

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

namespace Flat

variable (F : Flat A)

def Silent (q r : F.Q) : Prop := F.Walk (X := Unit) (fun _ _ _ => False) q r () ()

theorem Silent.walk {F : Flat A} {q r : F.Q} (h : F.Silent q r)
    (step : A → Rel X) (x : X) : F.Walk step q r x x := by
  apply Path.inv (J := fun s _ => F.Walk step q s x x) h ReflTransGen.refl
  intro i _ _ hu he
  refine ReflTransGen.tail hu ⟨i,rfl,rfl,?_⟩
  cases ha : F.label i with
  | none => simp [ha,action]
  | some a => rw [ha] at he; exact False.elim he

theorem Silent.back {F : Flat A} {q r : F.Q} (h : F.Silent q r)
    (i : F.I) (ha : F.label i = none) (he : F.dst i = q) : F.Silent (F.src i) r := by
  subst q
  apply ReflTransGen.head _ h
  exact ⟨i,rfl,rfl,by simp [ha,action]⟩

abbrev order := Nat.card (Option F.Q)
def tag : Option F.Q ≃ Fin F.order := Finite.equivFin _

def Emits (u : Fin F.order) (a : A) (v : Fin F.order) : Prop :=
  ∃ (q : F.Q) (i : F.I), u = F.tag (some q) ∧ F.Silent q (F.src i) ∧
    F.label i = some a ∧ (v = F.tag (some (F.dst i)) ∨ v = F.tag none ∧ F.Silent (F.dst i) F.stop)

theorem finite_arcs : {t : Fin F.order × A × Fin F.order | F.Emits t.1 t.2.1 t.2.2}.Finite := by
  have hs : {a | some a ∈ Set.range F.label}.Finite :=
    (Set.finite_range _).preimage (fun _ _ _ _ h => Option.some.inj h)
  apply (Set.finite_univ.prod (hs.prod Set.finite_univ)).subset
  rintro ⟨u,a,v⟩ ⟨q,i,_,_,ha,_⟩
  exact ⟨mem_univ _,⟨i,ha⟩,mem_univ _⟩

def program : Program F.order A :=
  ⟨F.tag (some F.start),F.tag none,F.finite_arcs.toFinset.toList⟩

theorem mem {t : Fin F.order × A × Fin F.order} :
    t ∈ F.program.arcs ↔ F.Emits t.1 t.2.1 t.2.2 := by simp [program]

theorem noExit : NoExit F.program := by
  intro e he
  obtain ⟨q,i,hq,_⟩ := F.mem.mp he
  rw [hq]
  intro h
  have he : some q = none := F.tag.injective h
  contradiction

def decode (i : Fin F.order) := (F.tag.symm i).getD F.stop

variable {F} {step : A → Rel X} {x y : X}

theorem decode_reaches {p : Fin F.order} (h : Reaches F.program step x p y) :
    F.Walk step F.start (F.decode p) x y := by
  suffices ∀ w, ReflTransGen (fun s t : Fin F.order × X =>
      ∃ a, (s.1,a,t.1) ∈ F.program.arcs ∧ step a s.2 t.2) (F.program.initial,x) w →
      F.Walk step F.start (F.decode w.1) x w.2 from this (p,y) h
  intro w hw
  induction hw with
  | refl =>
    simp only [program,decode,Equiv.symm_apply_apply,Option.getD_some]
    exact ReflTransGen.refl
  | @tail v w _ he ih =>
    obtain ⟨a,ha,hs⟩ := he
    obtain ⟨q,i,hq,hu,hi,hv⟩ := F.mem.mp ha
    change v.1 = _ at hq
    simp [hq,decode] at ih
    have hh : F.Walk step F.start (F.dst i) x w.2 :=
      ReflTransGen.tail (Path.trans ih (hu.walk step _)) ⟨i,rfl,rfl,by simpa [hi,action] using hs⟩
    rcases hv with h|⟨h,h'⟩
    · change w.1 = _ at h
      simpa [decode,h] using hh
    · change w.1 = _ at h
      simpa [decode,h,Walk] using Path.trans hh (h'.walk step w.2)

def Recorded (F : Flat A) (step : A → Rel X) (x : X) (q : F.Q) (y : X) : Prop :=
  (∃ r, Reaches F.program step x (F.tag (some r)) y ∧ F.Silent r q) ∧
    (F.Silent q F.stop → x ≠ y → Reaches F.program step x F.program.terminal y)

theorem record {q : F.Q} (h : F.Walk step F.start q x y) : F.Recorded step x q y := by
  apply Path.inv (J := F.Recorded step x) h
  · exact ⟨⟨F.start,ReflTransGen.refl,ReflTransGen.refl⟩,fun _ h => (h rfl).elim⟩
  · rintro i u v ⟨⟨r,hr,hs⟩,ht⟩ he
    cases ha : F.label i with
    | none =>
      rw [ha] at he
      change u = v at he
      subst v
      refine ⟨⟨r,hr,ReflTransGen.tail hs ⟨i,rfl,rfl,by simp [ha,action]⟩⟩,fun h' => ?_⟩
      exact ht (h'.back i ha rfl)
    | some a =>
      rw [ha] at he
      exact ⟨⟨F.dst i,ReflTransGen.tail hr
        ⟨a,F.mem.mpr ⟨r,i,rfl,hs,ha,Or.inl rfl⟩,he⟩,ReflTransGen.refl⟩,
        fun h' _ => ReflTransGen.tail hr ⟨a,F.mem.mpr ⟨r,i,rfl,hs,ha,Or.inr ⟨rfl,h'⟩⟩,he⟩⟩

end Flat

theorem compile (C : Code A) (step : A → Rel X) {P : A → Prop} (h : Code.All P C) :
    ∃ (k : ℕ) (M : Program k A), NoExit M ∧ (∀ e ∈ M.arcs, P e.2.1) ∧
      (∀ x y, Reaches M step x M.terminal y → Code.Run step C x y) ∧
      (∀ x y, x ≠ y → Code.Run step C x y → Reaches M step x M.terminal y) ∧
      (∀ good x, Code.Safe step good C x → ∀ p y, Reaches M step x p y → good y) := by
  obtain ⟨F,hF⟩ := Flat.flatten C step
  refine ⟨_,F.program,F.noExit,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨q,i,_,_,hi,_⟩ := F.mem.mp he
    exact hF.all P h _ _ hi
  · intro x y hr
    apply (hF.run x y).mp
    simpa [Flat.program,Flat.decode] using Flat.decode_reaches hr
  · intro x y hn hr
    exact (Flat.record ((hF.run x y).mpr hr)).2 ReflTransGen.refl hn
  · intro good x hx p y hr
    exact hF.safe good x hx _ y (Flat.decode_reaches hr)

end GraphCode
end OpenLoop
end
