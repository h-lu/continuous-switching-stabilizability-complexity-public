module

public import Statement

/-!
Define the finite stack instructions and their control locations for compilation into the
frozen TM2 model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


/- A four-stack programming language. Atomic commands are witnessed by finite
TM2 statements and always leave the finite register in its neutral state. -/

open Turing TM2
inductive Port where
  | a | b | x | y
  deriving DecidableEq

instance : Fintype Port := ⟨{.a,.b,.x,.y},fun k => by cases k <;> simp⟩

open Port
abbrev Mem := Port → Bits
abbrev Γ (_ : Port) := Bool
abbrev Op (Λ : Type) := Stmt Γ Λ (Option Bool)

def boxes (u v w z : Bits) : Mem
  | a => u
  | b => v
  | x => w
  | y => z

def change (k : Port) (g : Bits → Bits) (s : Mem) := Function.update s k (g (s k))
def sense (k : Port) (t : Option Bool → Bool) (s : Mem) := t (s k).head?

def Direct (f : Mem → Mem) :=
  ∀ (Λ : Type) (q : Op Λ), ∃ p : Op Λ, ∀ s : Mem, stepAux p none s = stepAux q none (f s)

namespace Direct
open Stmt
variable {f g : Mem → Mem}

theorem skip : Direct id := fun _ q => ⟨q,fun _ => rfl⟩

theorem seq (h : Direct f) (k : Direct g) : Direct (g ∘ f) := by
  intro Λ q
  obtain ⟨p,hp⟩ := k Λ q
  obtain ⟨r,hr⟩ := h Λ p
  exact ⟨r,fun s => (hr s).trans (hp _)⟩

theorem give (k : Port) (b : Bool) : Direct (change k (b :: ·)) :=
  fun _ q => ⟨push k (fun _ => b) q,fun _ => rfl⟩

theorem take (k : Port) : Direct (change k List.tail) :=
  fun _ q => ⟨pop k (fun _ _ => none) q,fun _ => rfl⟩

def branchOp {Λ : Type} (k : Port) (t : Option Bool → Bool) (p q : Op Λ) : Op Λ :=
  peek k (fun _ o => o) (branch t (load (fun _ => none) p) (load (fun _ => none) q))

theorem branch_eq {Λ : Type} (k : Port) (t : Option Bool → Bool) (p q : Op Λ) (s : Mem) :
    stepAux (branchOp k t p q) none s =
      cond (sense k t s) (stepAux p none s) (stepAux q none s) := rfl

theorem split (k : Port) (t : Option Bool → Bool) (h : Direct f) (l : Direct g) :
    Direct (fun s => cond (sense k t s) (f s) (g s)) := by
  intro Λ q
  obtain ⟨p,hp⟩ := h Λ q
  obtain ⟨r,hr⟩ := l Λ q
  refine ⟨branchOp k t p r,fun s => ?_⟩
  rw [branch_eq,hp,hr]
  dsimp only
  cases sense k t s <;> rfl

end Direct

inductive Cmd where
  | act (f : Mem → Mem) (h : Direct f)
  | seq (p q : Cmd)
  | cond (k : Port) (test : Option Bool → Bool) (p q : Cmd)
  | loop (k : Port) (test : Option Bool → Bool) (p : Cmd)

inductive Run : Cmd → Mem → Mem → ℕ → Prop where
  | step {f} (h : Direct f) (s) : Run (.act f h) s (f s) 1
  | seq {p q s t u m n} : Run p s t m → Run q t u n → Run (.seq p q) s u (m+n)
  | yes {k b s p t n} (q) : sense k b s = true → Run p s t n → Run (.cond k b p q) s t (1+n)
  | no {k b s q t n} (p) : sense k b s = false → Run q s t n → Run (.cond k b p q) s t (1+n)
  | done {k b s} (p) : sense k b s = false → Run (.loop k b p) s s 1
  | more {k b s p t u m n} : sense k b s = true → Run p s t m →
      Run (.loop k b p) t u n → Run (.loop k b p) s u (1+(m+n))
  | mono {p s t m n} : Run p s t m → m ≤ n → Run p s t n

namespace Cmd

def Loc : Cmd → Type
  | .act _ _ => Unit
  | .seq p q => Sum p.Loc q.Loc
  | .cond _ _ p q => Option (Sum p.Loc q.Loc)
  | .loop _ _ p => Option p.Loc

def first : (c : Cmd) → c.Loc
  | .act _ _ => ()
  | .seq p _ => Sum.inl p.first
  | .cond _ _ _ _ => none
  | .loop _ _ _ => none

instance (c : Cmd) : Finite c.Loc := by
  induction c with
  | act => exact inferInstanceAs (Finite Unit)
  | seq p q hp hq => exact inferInstanceAs (Finite (Sum p.Loc q.Loc))
  | cond k t p q hp hq => exact inferInstanceAs (Finite (Option (Sum p.Loc q.Loc)))
  | loop k t p hp => exact inferInstanceAs (Finite (Option p.Loc))

variable {Λ : Type}

def jump (l : Λ) : Op Λ := .goto (fun _ => l)

def code : (c : Cmd) → (c.Loc → Λ) → Λ → c.Loc → Op Λ
  | .act _ h, _, e, _ => (h Λ (jump e)).choose
  | .seq p q, i, _, .inl j => p.code (i ∘ Sum.inl) (i (.inr q.first)) j
  | .seq _ q, i, e, .inr j => q.code (i ∘ Sum.inr) e j
  | .cond k t p q, i, _, none => Direct.branchOp k t
      (jump (i (some (.inl p.first)))) (jump (i (some (.inr q.first))))
  | .cond _ _ p _, i, e, some (.inl j) => p.code (i ∘ some ∘ Sum.inl) e j
  | .cond _ _ _ q, i, e, some (.inr j) => q.code (i ∘ some ∘ Sum.inr) e j
  | .loop k t p, i, e, none => Direct.branchOp k t (jump (i (some p.first))) (jump e)
  | .loop _ _ p, i, _, some j => p.code (i ∘ some) (i none) j

end Cmd

end OpenLoop.Timed
end
