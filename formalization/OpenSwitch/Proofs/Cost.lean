module

public import OpenSwitch.Proofs.StackPairs
public import OpenSwitch.Proofs.StackVerify
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
Polynomial majorants for lengths, running times and composition of coded functions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Polynomial

abbrev Cost := Polynomial ℕ

theorem eval_le (p : Cost) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  induction p using Polynomial.induction_on' with
  | add _ _ ih ig => rw [eval_add,eval_add]; exact Nat.add_le_add ih ig
  | monomial i a =>
    rw [eval_monomial,eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

def Small {ι : Type} (s f : ι → ℕ) := ∃ p : Cost, ∀ i, f i ≤ p.eval (s i)

namespace Small
variable {ι κ : Type} {s t f g : ι → ℕ}

theorem refl (s : ι → ℕ) : Small s s := ⟨X,by simp⟩
theorem const (n : ℕ) : Small s (fun _ => n) := ⟨C n,by simp⟩
theorem of_le (h : ∀ i, f i ≤ s i) : Small s f := ⟨X,by simpa⟩
theorem mono (h : Small s f) (hle : ∀ i, g i ≤ f i) : Small s g :=
  let ⟨p,hp⟩ := h
  ⟨p,fun i => (hle i).trans (hp i)⟩
theorem add (h : Small s f) (l : Small s g) : Small s (fun i => f i + g i) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := l
  exact ⟨p+q,fun i => by rw [eval_add]; exact Nat.add_le_add (hp i) (hq i)⟩
theorem mul (h : Small s f) (l : Small s g) : Small s (fun i => f i * g i) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := l
  exact ⟨p*q,fun i => by rw [eval_mul]; exact Nat.mul_le_mul (hp i) (hq i)⟩
theorem pow (h : Small s f) (k : ℕ) : Small s (fun i => f i ^ k) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p^k,fun i => by rw [eval_pow]; exact Nat.pow_le_pow_left (hp i) _⟩
theorem eval (h : Small s f) (p : Cost) : Small s (fun i => p.eval (f i)) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨p.comp q,fun i => by rw [eval_comp]; exact eval_le p (hq i)⟩
theorem trans (h : Small s t) (l : Small t f) : Small s f :=
  let ⟨p,hp⟩ := l
  (h.eval p).mono hp
theorem sub (h : Small s f) (r : κ → ι) : Small (fun k => s (r k)) (fun k => f (r k)) :=
  let ⟨p,hp⟩ := h
  ⟨p,fun k => hp (r k)⟩

end Small

/-- Only inputs in the range of the representation are required to run.
At the final interface the range is all bit strings. -/
def Fast {ι : Type} (c f : ι → Bits) : Prop :=
  Small (fun i => (c i).length) (fun i => (f i).length) ∧
  ∃ p : Cmd, ∃ q : Cost, ∀ i w z,
    Run p (boxes (c i) [] w z) (boxes (f i) [] w z) (q.eval (c i).length)

namespace Fast
open Port
variable {ι κ : Type} {c f g : ι → Bits}

theorem size (h : Fast c f) : Small (fun i => (c i).length) (fun i => (f i).length) := h.1

theorem poly {f : Bits → Bits} (h : Fast id f) : Poly f :=
  let ⟨p,q,hp⟩ := h.2
  poly_of_run (p := p) (P := q) (fun w => hp w [] [])

theorem make {t : ι → ℕ} (p : Cmd)
    (hf : Small (fun i => (c i).length) (fun i => (f i).length))
    (ht : Small (fun i => (c i).length) t)
    (h : ∀ i w z, Run p (boxes (c i) [] w z) (boxes (f i) [] w z) (t i)) :
    Fast c f :=
  let ⟨q,hq⟩ := ht
  ⟨hf,p,q,fun i w z => (h i w z).mono (hq i)⟩

theorem self (c : ι → Bits) : Fast c c :=
  make (atom Direct.skip) (Small.refl _) (Small.const 1) fun _ _ _ => Run.step _ _

theorem const (v : Bits) : Fast c (fun _ => v) :=
  make (erase.seq (atom (Direct.pushList a v))) (Small.const _)
    ((((Small.const 2).mul (Small.refl _)).add (Small.const 1)).add (Small.const 1))
    fun i w z => (erase_spec _ _ _ _).seq (Run.act (Direct.pushList a v) (by rw [change_a,List.append_nil]))

theorem eq (h : Fast c f) (e : ∀ i, f i = g i) : Fast c g := funext e ▸ h

theorem sub (h : Fast c f) (r : κ → ι) : Fast (fun k => c (r k)) (fun k => f (r k)) :=
  let ⟨p,q,hp⟩ := h.2
  ⟨h.1.sub r,p,q,fun k => hp (r k)⟩

theorem trans (h : Fast c f) (l : Fast f g) : Fast c g := by
  obtain ⟨p,q,hp⟩ := h.2
  obtain ⟨u,v,hu⟩ := l.2
  exact make (p.seq u) (h.1.trans l.1) (((Small.refl _).eval q).add (h.1.eval v))
    fun i w z => (hp i w z).seq (hu i w z)

theorem along (h : Fast c f) (r : κ → ι) {d : κ → Bits} (hc : Fast d (fun k => c (r k))) :
    Fast d (fun k => f (r k)) := hc.trans (h.sub r)

theorem pair (h : Fast c f) (l : Fast c g) : Fast c (fun i => join (f i) (g i)) := by
  obtain ⟨p,q,hp⟩ := h.2
  obtain ⟨u,v,hu⟩ := l.2
  have h₁ := (((Small.const 2).mul h.size).add (Small.const 1)).add l.size
  have h₂ := ((((((Small.const 6).mul (Small.refl _)).add ((Small.const 4).mul h.size)).add
    ((Small.const 4).mul l.size)).add ((Small.refl _).eval q)).add ((Small.refl _).eval v)).add
    (Small.const 12)
  exact make (t := _) (together p u) (by simp only [join_length]; exact h₁) h₂
    fun i => together_spec (hp i) (hu i)
end Fast

end OpenLoop.Timed
end
