module

public import OpenSwitch.Proofs.PrefixRule

/-!
Recover the unique term at a prefix using the stored values of proper suffixes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

namespace Memo


def zeroT := ExprR.integer 0
def zeroF := FormR.eq zeroT zeroT

theorem termUnique : Unique ExprR := term_prefix
theorem formUnique : Unique FormR := form_prefix

theorem term_decode (x : ExprR) (s : Bits) : decode zeroT (termCode x ++ s) = (x,s) :=
  correct termUnique .. 
theorem form_decode (x : FormR) (s : Bits) : decode zeroF (formulaCode x ++ s) = (x,s) :=
  correct formUnique .. 

def termList (s : Bits) (g : Bits → ExprR × Bits) :=
  let t := s.drop 2
  let a := g t
  let b := g a.2
  [(ExprR.integer (readInt t).1,(readInt t).2),
    (ExprR.var (readNat t).1,(readNat t).2),
    (ExprR.add a.1 b.1,b.2),(ExprR.mul a.1 b.1,b.2)]

def Prior (s : Bits) (a : α) (g : Bits → α × Bits) :=
  ∀ u, u <:+ s → u.length < s.length → g u = decode a u

theorem term_hit (s : Bits) (g : Bits → ExprR × Bits) (h : Prior s zeroT g)
    (x : ExprR) (v : Bits) (he : write x ++ v = s) : (x,v) ∈ termList s g := by
  change termCode x ++ v = s at he
  subst s
  cases x with
  | integer x => simp [termList,termCode]
  | var x => simp [termList,termCode]
  | add x y | mul x y =>
    have h1 := h (termCode x ++ (termCode y ++ v))
      (by simp only [termCode,List.append_assoc]; exact List.suffix_append _ _) (by simp [termCode])
    have h2 := h (termCode y ++ v)
      (by
        simp only [termCode,List.append_assoc]
        exact (List.suffix_append _ _).trans (List.suffix_append _ _))
      (by simp [termCode]; omega)
    simp [termList,termCode,h1,h2,term_decode]

structure TermRules (F : ExprR → β) : Prop where
  size : Sized F
  int : ∀ {κ : Type} {d : κ → Bits} {x : κ → ℤ}, Works d x → Works d (fun i => F (.integer (x i)))
  var : ∀ {κ : Type} {d : κ → Bits} {x : κ → ℕ}, Bin d x → Works d (fun i => F (.var (x i)))
  add : ∀ {κ : Type} {d : κ → Bits} {x y : κ → ExprR}, Data d F x → Data d F y →
    Works d (fun i => F (.add (x i) (y i)))
  mul : ∀ {κ : Type} {d : κ → Bits} {x y : κ → ExprR}, Data d F x → Data d F y →
    Works d (fun i => F (.mul (x i) (y i)))

theorem TermRules.parse {F : ExprR → β} (h : TermRules F) {s : ι → Bits} (hs : Works c s) :
    Info c F (fun i => decode zeroT (s i)) := by
  refine WorksBook _ (zeroT,[]) _ (decoded_size zeroT h.size) ?_ hs
  intro κ d w g hw he hg
  have ht := hw.drop (Works.const 2)
  have ha := hg _ ht
  have hb := hg _ ha.1.snd
  have hx := ht.readInteger
  have hy := ht.readBin
  have hA := Data.node (F := F) hx.fst.atomZ (h.int hx.fst) hx.snd
  have hB := Data.node (F := F) (Works.atomN hy) (h.var hy) ht.afterFrame
  have hl : Data d F (fun i => (g i ((w i).drop 2)).1) := ⟨ha.1.fst,ha.2⟩
  have hr : Data d F (fun i => (g i (g i ((w i).drop 2)).2).1) := ⟨hb.1.fst,hb.2⟩
  have hC := Data.node (F := F) (hl.1.plus hr.1) (h.add hl hr) hb.1.snd
  have hD := Data.node (F := F) (hl.1.times hr.1) (h.mul hl hr) hb.1.snd
  exact (hA.fallback hw (hB.fallback hw (hC.fallback hw
    (hD.fallback hw (Data.const _ (zeroT,[])))))).eq fun i =>
      selection termUnique _ _ (termList (w i) (g i)) (term_hit _ _ (he i))

end Memo
end OpenLoop.Timed
end
