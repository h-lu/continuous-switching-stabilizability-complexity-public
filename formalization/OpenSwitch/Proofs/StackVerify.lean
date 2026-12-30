module

public import OpenSwitch.Proofs.StackCode

/-!
Simulate each program run by machine transitions and turn its time bound into polynomial
computation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Turing TM2 StateTransition

abbrev Config (Λ : Type) := Cfg Γ Λ (Option Bool)

def atLoc {Λ : Type} (l : Λ) (s : Mem) : Config Λ := ⟨some l,none,s⟩

variable {Λ : Type} {M : Λ → Op Λ}
def Path (M : Λ → Op Λ) (l : Λ) (s : Mem) (e : Λ) (u : Mem) (t : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step M) (atLoc l s) (some (atLoc e u)) t)

namespace Path
variable {l i e : Λ} {s u r : Mem} {m n : ℕ}

theorem one (h : stepAux (M l) none s = atLoc e u) : Path M l s e u 1 :=
  ⟨⟨⟨1,congrArg some h⟩,le_rfl⟩⟩

theorem chain (h : Path M l s i r m) (g : Path M i r e u n) : Path M l s e u (m+n) := by
  rw [add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ h.some g.some⟩

theorem mono (h : Path M l s e u m) (hm : m ≤ n) : Path M l s e u n :=
  ⟨⟨h.some.toEvalsTo,h.some.steps_le_m.trans hm⟩⟩

end Path

open Cmd
theorem Run.simulate {p : Cmd} {s u : Mem} {n : ℕ} (h : Run p s u n)
    (M : Λ → Op Λ) (i : p.Loc → Λ) (e : Λ) (he : ∀ l, M (i l) = p.code i e l) :
    Path M (i p.first) s e u n := by
  induction h generalizing e with
  | step h s =>
    apply Path.one
    rw [he]
    exact (h Λ (jump e)).choose_spec _
  | @seq p q s t u m n h g ih ig =>
    exact (ih (i ∘ Sum.inl) (i (.inr q.first)) (fun j => he (.inl j))).chain
      (ig (i ∘ Sum.inr) e (fun j => he (.inr j)))
  | @yes k b s p t n q hs h ih =>
    refine Path.chain ?_ (ih (i ∘ some ∘ Sum.inl) e (fun j => he (some (.inl j))))
    apply Path.one
    rw [he,first,Cmd.code,Direct.branch_eq,hs]
    rfl
  | @no k b s q t n p hs h ih =>
    refine Path.chain ?_ (ih (i ∘ some ∘ Sum.inr) e (fun j => he (some (.inr j))))
    apply Path.one
    rw [he,first,Cmd.code,Direct.branch_eq,hs]
    rfl
  | done p hs =>
    apply Path.one
    rw [he,first,Cmd.code,Direct.branch_eq,hs]
    rfl
  | @more k b s p t u m n hs h g ih ig =>
    refine Path.chain ?_ ((ih (i ∘ some) (i none) (fun j => he (some j))).chain (ig i e he))
    apply Path.one
    rw [he,first,Cmd.code,Direct.branch_eq,hs]
    rfl
  | mono _ hn ih => exact (ih i e he).mono hn

def compiled (p : Cmd) : FinTM2 where
  K := Port
  k₀ := .a
  k₁ := .a
  Γ := Γ
  Λ := Option p.Loc
  ΛFin := Fintype.ofFinite _
  main := some p.first
  σ := Option Bool
  initialState := none
  m := fun
    | none => .halt
    | some l => p.code some none l

def empty (w : Bits) := boxes w [] [] []

theorem Run.machine {p : Cmd} {w y : Bits} {n : ℕ} (h : Run p (empty w) (empty y) n) :
    Nonempty (TM2OutputsInTime (compiled p) w (some y) (1+n)) := by
  let M : Option p.Loc → Op (Option p.Loc) := (compiled p).m
  have hr := (h.simulate M some none (fun _ => rfl)).some
  have hi : atLoc (some p.first) (empty w) = initList (compiled p) w := by
    unfold atLoc initList
    congr 1
    funext k; cases k <;> rfl
  have he : EvalsToInTime (TM2.step M) (atLoc none (empty y)) (some (haltList (compiled p) y)) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (Cfg.mk none none (empty y) : Config (Option p.Loc)) = some _
    unfold haltList
    congr 2
    funext k; cases k <;> rfl
  rw [hi] at hr
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ hr he⟩

theorem poly_of_run {f : Bits → Bits} {p : Cmd} {P : Polynomial ℕ}
    (h : ∀ w : Bits, Run p (empty w) (empty (f w)) (P.eval w.length)) : Poly f := by
  let e : Bool ≃ Bool := Equiv.refl _
  have hout (w : Bits) : Nonempty (TM2OutputsInTime (compiled p) (w.map e.invFun)
      (some ((f w).map e.invFun)) ((1+P).eval w.length)) := by
    have hm (s : Bits) : s.map e.invFun = s := by change s.map id = s; exact List.map_id _
    let check := fun (u v : Bits) (n : ℕ) => Nonempty (TM2OutputsInTime (compiled p) u (some v) n)
    change check (w.map e.invFun) ((f w).map e.invFun) _
    rw [hm,hm,Polynomial.eval_add,Polynomial.eval_one]
    exact (h w).machine
  exact ⟨{ tm := compiled p
           inputAlphabet := e
           outputAlphabet := e
           time := 1+P
           outputsFun := fun w => (hout w).some },fun i => inferInstanceAs (Finite Bool)⟩

end OpenLoop.Timed
end
