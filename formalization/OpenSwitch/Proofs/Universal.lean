module

public import Statement
public import OpenSwitch.Vendor.Hilbert10.DPRM
public import OpenSwitch.Vendor.Hilbert10.NormalForm
public import Mathlib.Algebra.MvPolynomial.Monad
/-! From the universal partial recursive function to one fixed polynomial. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

open Nat.Partrec

theorem halt_complete : CompleteNat Halt := by
  refine ⟨Partrec.comp (ComputablePred.halting_problem_re 0) (Computable.ofNat Code),?_,?_⟩
  · intro hc
    apply ComputablePred.halting_problem 0
    have h : ComputablePred fun c : Code => Halt (Encodable.encode c) :=
      (hc.decide.comp Computable.encode).computablePred
    exact h.of_eq fun c => by simp [Halt]
  · intro Q hQ
    have h := Partrec.map hQ (Computable.const (0:ℕ)).to₂
    obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
    refine ⟨fun n => Encodable.encode (c.comp (Code.const n)),
      Computable.encode.comp (Code.primrec₂_comp.comp (Primrec.const _) Code.primrec_const).to_comp,
      fun n => ?_⟩
    rw [Halt,Denumerable.ofNat_encode]
    change Q n ↔ ((Code.eval (Code.const n) 0).bind c.eval).Dom
    rw [Code.eval_const]
    rw [hc]
    simp [Part.bind_some,Part.assert]

namespace Source
open MvPolynomial
variable {q : ℕ}

def substPos : (Fin 1 ⊕ Fin q) → MvPolynomial (Fin (q+1)) ℤ :=
  Sum.elim (fun _ => X 0) fun i => X i.succ - 1

theorem eval_pos (p : MvPolynomial (Fin 1 ⊕ Fin q) ℤ) (e : ℕ) (t : Fin q → ℕ) :
    eval (Fin.cons (e:ℤ) (fun i => ((t i + 1 : ℕ):ℤ))) (bind₁ substPos p) =
      eval (Sum.elim (fun _ => (e:ℤ)) fun i => (t i:ℤ)) p := by
  rw [← aeval_eq_eval,aeval_bind₁]
  simp only [aeval_eq_eval]
  congr 2
  funext i
  cases i <;> simp [substPos]

theorem universal : ∃ (q : ℕ) (P : MvPolynomial (Fin (q+1)) ℤ),
    ∀ e, Halt e ↔ IntegerRoot P e := by
  obtain ⟨q,p,hp⟩ := (Hilbert10.dioph_iff_exists_fin_mvPolynomial
    (fun v : Fin 1 → ℕ => Halt (v 0))).mp (Hilbert10.REPred.dioph_nat halt_complete.1)
  refine ⟨q,bind₁ substPos p,fun e => ?_⟩
  have h : Halt e ↔ ∃ t : Fin q → ℕ,
      eval (Sum.elim (fun _ => (e:ℤ)) fun i => (t i:ℤ)) p = 0 := hp (fun _ => e)
  rw [h]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨fun i => t i + 1,fun i => Nat.succ_pos _,(eval_pos p e t).trans ht⟩
  · rintro ⟨t,ht,he⟩
    refine ⟨fun i => t i - 1,?_⟩
    rw [← eval_pos]
    simpa only [Nat.sub_add_cancel (ht _)] using he

end Source
end OpenLoop
end
