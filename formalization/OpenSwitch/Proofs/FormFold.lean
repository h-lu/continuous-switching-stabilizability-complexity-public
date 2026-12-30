module

public import OpenSwitch.Proofs.TermFold

/-!
Fold the stored suffix results to parse a formula without repeatedly traversing its
subexpressions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

namespace Memo


def formList (s : Bits) (g : Bits → FormR × Bits) :=
  let t := s.drop 3
  let a := g t
  let b := g a.2
  let m := decode zeroT t
  let n := decode zeroT m.2
  [(FormR.eq m.1 n.1,n.2),(FormR.lt m.1 n.1,n.2),(FormR.neg a.1,a.2),
    (FormR.conj a.1 b.1,b.2),(FormR.disj a.1 b.1,b.2)]

theorem form_hit (s : Bits) (g : Bits → FormR × Bits) (h : Prior s zeroF g)
    (x : FormR) (v : Bits) (he : write x ++ v = s) : (x,v) ∈ formList s g := by
  change formulaCode x ++ v = s at he
  subst s
  cases x with
  | eq x y | lt x y => simp [formList,formulaCode,term_decode]
  | neg x =>
    have h1 := h (formulaCode x ++ v)
      (by simp only [formulaCode,List.append_assoc]; exact List.suffix_append _ _)
      (by simp [formulaCode]; omega)
    simp [formList,formulaCode,h1,form_decode]
  | conj x y | disj x y =>
    have h1 := h (formulaCode x ++ (formulaCode y ++ v))
      (by simp only [formulaCode,List.append_assoc]; exact List.suffix_append _ _)
      (by simp [formulaCode]; omega)
    have h2 := h (formulaCode y ++ v)
      (by
        simp only [formulaCode,List.append_assoc]
        exact (List.suffix_append _ _).trans (List.suffix_append _ _))
      (by simp [formulaCode]; omega)
    simp [formList,formulaCode,h1,h2,form_decode]

structure FormRules (E : ExprR → γ) (F : FormR → β) : Prop where
  terms : TermRules E
  size : Sized F
  eq : ∀ {κ : Type} {d : κ → Bits} {x y : κ → ExprR}, Data d E x → Data d E y →
    Works d (fun i => F (.eq (x i) (y i)))
  lt : ∀ {κ : Type} {d : κ → Bits} {x y : κ → ExprR}, Data d E x → Data d E y →
    Works d (fun i => F (.lt (x i) (y i)))
  neg : ∀ {κ : Type} {d : κ → Bits} {x : κ → FormR}, Data d F x →
    Works d (fun i => F (.neg (x i)))
  conj : ∀ {κ : Type} {d : κ → Bits} {x y : κ → FormR}, Data d F x → Data d F y →
    Works d (fun i => F (.conj (x i) (y i)))
  disj : ∀ {κ : Type} {d : κ → Bits} {x y : κ → FormR}, Data d F x → Data d F y →
    Works d (fun i => F (.disj (x i) (y i)))

theorem Data.first {a : ι → α × Bits} {F : α → β} (h : Info c F a) :
    Data c F (fun i => (a i).1) := ⟨h.1.fst,h.2⟩

theorem FormRules.parse {E : ExprR → γ} {F : FormR → β} (h : FormRules E F) {s : ι → Bits}
    (hs : Works c s) : Info c F (fun i => decode zeroF (s i)) := by
  refine WorksBook _ (zeroF,[]) _ (decoded_size zeroF h.size) ?_ hs
  intro κ d w g hw he hg
  have ht := hw.drop (Works.const 3)
  have ha := hg _ ht
  have hb := hg _ ha.1.snd
  have hx := h.terms.parse ht
  have hy := h.terms.parse hx.1.snd
  have hA := Data.node (F := F) (hx.1.fst.equal hy.1.fst) (h.eq hx.first hy.first) hy.1.snd
  have hB := Data.node (F := F) (hx.1.fst.less hy.1.fst) (h.lt hx.first hy.first) hy.1.snd
  have hC := Data.node (F := F) ha.1.fst.deny (h.neg ha.first) ha.1.snd
  have hD := Data.node (F := F) (ha.1.fst.both hb.1.fst) (h.conj ha.first hb.first) hb.1.snd
  have hE := Data.node (F := F) (ha.1.fst.either hb.1.fst) (h.disj ha.first hb.first) hb.1.snd
  exact (hA.fallback hw (hB.fallback hw (hC.fallback hw
    (hD.fallback hw (hE.fallback hw (Data.const _ (zeroF,[]))))))).eq fun i =>
      selection formUnique _ _ (formList (w i) (g i)) (form_hit _ _ (he i))

end Memo
end OpenLoop.Timed
end
