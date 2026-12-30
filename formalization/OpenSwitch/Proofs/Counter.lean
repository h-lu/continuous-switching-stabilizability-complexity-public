module

public import OpenSwitch.Proofs.Verifier
public import OpenSwitch.Proofs.Universal
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.DeriveFintype
/-! Finite counter programs, their deterministic iteration and enumeration. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Counter
variable {k : ℕ}

open Relation
abbrev Store := Fin 2 → ℕ

def execute (p : Fin k) (v : Store) (o : CounterOp k) : Fin k × Store :=
  match o with
  | .inc i j => (j,Function.update v i (v i + 1))
  | .test i u w =>
    if v i = 0 then (u,v) else (w,Function.update v i (v i - 1))
  | .stop => (p,v)

def tick (M : Machine k) (s : Fin k × Store) := execute s.1 s.2 (M.code s.1)

variable {M : Machine k}

theorem tick_step {s t} (h : machineStep M s t) : tick M s = t := by
  unfold machineStep at h
  unfold tick execute
  cases he : M.code s.1 <;> simp only [he] at h ⊢
  · exact h.symm
  · split at h <;> split <;> first | contradiction | exact h.symm
 

theorem step_tick (M : Machine k) (s) :
    ReflTransGen (machineStep M) s (tick M s) := by
  unfold tick execute
  cases he : M.code s.1 with
  | stop => exact .refl
  | inc => exact .single (by simp [machineStep,he])
  | test i u w => apply ReflTransGen.single; by_cases h : s.2 i = 0 <;> simp [machineStep,he,h]

theorem ticks {s t} : ReflTransGen (machineStep M) s t ↔ ∃ n : ℕ, (tick M)^[n] s = t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail _ ht ih =>
      obtain ⟨n,rfl⟩ := ih
      exact ⟨n+1,(Function.iterate_succ_apply' _ _ _).trans (tick_step ht)⟩
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (step_tick M _)

theorem accepts_iff (M : Machine k) (ρ : ℕ) :
    Accepts M ρ ↔ ∃ n : ℕ, ((tick M)^[n] (M.initial,![ρ,0])).1 = M.accept := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨n,he⟩ := ticks.mp h
    exact ⟨n,congrArg Prod.fst he⟩
  · rintro ⟨n,he⟩
    exact ⟨_,ticks.mpr ⟨n,Prod.ext he rfl⟩⟩

theorem tuple_pr {α β : Type} [Primcodable α] [Primcodable β] {v : α → Fin d → β}
    (h : ∀ i, Primrec fun a => v a i) : Primrec v := by
  rw [Primrec.fin_curry]
  exact (((Primrec.fin_curry₁ (f := fun i a => v a i)).mpr h).comp Primrec.snd Primrec.fst).to₂

open Primrec

theorem update_pr (i : Fin 2) {f : Store → ℕ} (hf : Primrec f) :
    Primrec fun v => Function.update v i (f v) := by
  apply tuple_pr
  intro j
  by_cases h : j = i
  · subst j; simpa using hf
  · simp only [Function.update_of_ne h]
    exact fin_app.comp Primrec.id (const _)

theorem tick_pr (M : Machine k) : Primrec (tick M) := by
  suffices Primrec₂ (fun p v => execute p v (M.code p)) from this
  apply fin_curry₁.mpr
  intro p
  cases M.code p with
  | stop => exact (const _).pair Primrec.id
  | inc i j => exact (const _).pair (update_pr i (succ.comp (fin_app.comp Primrec.id (const i))))
  | test i u w =>
    exact Primrec.ite (Primrec.eq.comp (fin_app.comp Primrec.id (const i)) (const 0))
      ((const u).pair Primrec.id)
      ((const w).pair (update_pr i (nat_sub.comp (fin_app.comp Primrec.id (const i)) (const 1))))

theorem accepts_re (M : Machine k) : REPred (Accepts M) := by
  have hv : Primrec fun a : ℕ × ℕ => (![a.1,0] : Store) := by
    apply tuple_pr; intro i; fin_cases i
    · exact fst
    · exact const _
  have ht := nat_iterate (h := fun _ => tick M) snd ((const M.initial).pair hv)
    (((tick_pr M).comp snd).to₂)
  exact (re_exists (P := fun ρ n => ((tick M)^[n] (M.initial,![ρ,0])).1 = M.accept)
    (Primrec.eq.comp (fst.comp ht) (const _)).computablePred).of_eq
      fun e => (accepts_iff M e).symm

theorem complete_of_reduction {P : ℕ → Prop} (hp : REPred P)
    {f : ℕ → ℕ} (hf : Computable f) (he : ∀ e, Halt e ↔ P (f e)) : CompleteNat P := by
  have h : Halt ≤₀ P := ⟨f,hf,he⟩
  exact ⟨hp,fun hc => halt_complete.2.1 (hc.computable_of_manyOneReducible h),
    fun Q hQ => (halt_complete.2.2 Q hQ).trans h⟩

theorem target_pr : Primrec targetNumber :=
  nat_pow.comp (const 2) (nat_mul.comp (const 14) (nat_pow.comp (const 2) Primrec.id))

end Counter
end OpenLoop
end
