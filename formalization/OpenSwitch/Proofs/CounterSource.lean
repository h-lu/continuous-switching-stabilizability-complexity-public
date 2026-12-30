module

public import OpenSwitch.Proofs.Transfers
/-! Equivalence of halting, with a positive number of machine steps per simulation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Counter
variable {k : ℕ}

open Hilbert10.RegisterMachine (Instr Config step run Halted Halts)

variable (P : List (Instr k))

def boundary (c : Config k) := cfg (k := k) (.main (clip P.length c.pc)) (pack c.regs) 0

theorem dispatch_run (o : Instr k) (v : Fin k → ℕ) :
    Runs P (cfg (dispatch P.length o) (pack v) 0) (boundary P (o.exec v)) := by
  cases o with
  | inc i p =>
    simpa [boundary,Instr.exec,dispatch,pack_inc] using multiply P i (clip P.length p) (pack v) 0
  | dec i p z =>
    by_cases h : v i = 0
    · simpa [boundary,Instr.exec,dispatch,h] using
        division_failure P i (clip P.length p) (clip P.length z) (pack_zero h)
    · simp only [boundary,Instr.exec,dispatch,h,ite_false]
      rw [pack_dec h]
      exact exact_division P i _ _ _

theorem stopped (s : Fin (size k P.length) × Store) (h : s.1 = (machine P).accept) :
    tick (machine P) s = s := by rw [tick,h,stop,execute,← h]

theorem at_boundary (c : Config k) :
    (boundary P c).1 = (machine P).accept ↔ Halted P c := by
  change mark (k := k) (.main (clip P.length c.pc)) = mark (.main (Fin.last _)) ↔ _
  rw [mark,mark,Equiv.apply_eq_iff_eq,Node.main.injEq,Fin.ext_iff]
  simp [clip,Halted]

theorem one_instruction (c : Config k) :
    ∃ n : ℕ, 0 < n ∧ (tick (machine P))^[n] (boundary P c) = boundary P (step P c) := by
  by_cases h : Halted P c
  · refine ⟨1,zero_lt_one,?_⟩
    rw [Hilbert10.RegisterMachine.step_of_halted h]
    exact stopped P _ ((at_boundary P _).mpr h)
  · have hl : c.pc < P.length := Nat.lt_of_not_ge h
    have he := List.getElem?_eq_getElem hl
    have he' : tick (machine P) (boundary P c) =
        cfg (dispatch P.length P[c.pc]) (pack c.regs) 0 := by
      rw [boundary,tick_cfg,codeFor,clip_val hl.le,he]
      rfl
    obtain ⟨n,hn⟩ := dispatch_run P P[c.pc] c.regs
    refine ⟨n+1,Nat.succ_pos _,?_⟩
    rw [Function.iterate_succ_apply,he',hn,Hilbert10.RegisterMachine.step_of_getElem? he]

theorem simulation (c : Config k) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ (tick (machine P))^[m] (boundary P c) = boundary P (run P c n) := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨m,hm,he⟩ := ih
    obtain ⟨l,hl,hs⟩ := one_instruction P (run P c n)
    exact ⟨l+m,by omega,by rw [Function.iterate_add_apply,he,hs,Hilbert10.RegisterMachine.run_succ]⟩

theorem sim_accept (c : Config k) :
    Halts P c ↔ ∃ n : ℕ, ((tick (machine P))^[n] (boundary P c)).1 = (machine P).accept := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨m,_,he⟩ := simulation P c n
    exact ⟨m,by rw [he]; exact (at_boundary P _).mpr hn⟩
  · rintro ⟨n,hn⟩
    obtain ⟨m,hm,he⟩ := simulation P c n
    have hstop := Function.iterate_fixed (stopped P _ hn) (m-n)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hm,he] at hstop
    exact ⟨n,(at_boundary P _).mp ((congrArg Prod.fst hstop).trans hn)⟩

theorem universal :
    ∃ (k : ℕ) (M : Machine k) (ρ : ℕ → ℕ),
      Computable ρ ∧ Computable (fun e => targetNumber (ρ e)) ∧
      M.code M.accept = .stop ∧ CompleteNat (Accepts M) ∧
      ∀ e, Halt e ↔ Accepts M (ρ e) := by
  obtain ⟨r,Q,hQ⟩ := register_source
  have hρ : Computable (fun e : ℕ => 2^e : ℕ → ℕ) :=
    (Primrec.nat_pow.comp (Primrec.const _) Primrec.id).to_comp
  have he (e) : Halt e ↔ Accepts (machine Q) (2^e) := by
    rw [hQ,sim_accept,accepts_iff]
    simp only [boundary,pack_start]
    rfl
  exact ⟨_,machine Q,_,hρ,target_pr.to_comp.comp hρ,stop Q,
    complete_of_reduction (accepts_re _) hρ he,he⟩

end Counter
end OpenLoop
end
