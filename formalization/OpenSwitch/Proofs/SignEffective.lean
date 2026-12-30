module

public import OpenSwitch.Proofs.SignPadding

/-!
Compute the padded table and both starting columns and readouts from the encoded circuit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace PolyCircuit
variable {D E : ℚ} {M N : RatMat 2} {X Y : Vec 3}

open Primrec Calc

theorem signed_pr : Primrec₂ signed := by
  apply Primrec₂.mk
  apply fn; intro i; fin_cases i
  · exact rat_add.comp (const _) snd
  · exact rat_sub.comp (const _) snd
  · exact rat_mul.comp (const _) (rat_neg.comp fst)

theorem weight_pr : Primrec weight :=
  rat_div.comp (rat_mul.comp (const _) (qsq Primrec.id)) (const _)

namespace SignFamily
variable (F : SignFamily)

theorem codes : Recorded id F.q := F.record

theorem index_code (i : Fin F.K) : Coded id fun e => (F.index e i).val := by
  have hc := ((Coded.const i.val).pair F.codes.count).pr (nat_lt.comp fst snd).decide
  exact (hc.cond (Coded.const i.val) F.codes.root).eq fun e => by
    by_cases h : i.val < F.h e <;> simp [index,q,h]
    rfl

theorem proj_comp (i : Fin F.K) : Computable fun e => F.P e i := by
  have hi := F.codes.vert (s := fun e => F.index e i) (F.index_code i)
  have hu := F.codes.inj hi F.codes.epsilon
  have hv := F.codes.ret (s := fun e => F.index e i) (F.index_code i) F.codes.epsilon
  exact computed (hu.pr₂ hv (Primrec₂.mk (mm fst snd)))

theorem table : EffectiveTable F.P :=
  effective_of_entries fun i j k => (atM Primrec.id j k).to_comp.comp (F.proj_comp i)

theorem z_comp : Computable F.z :=
  computed ((F.codes.inj (F.codes.vert F.codes.root) F.codes.epsilon).pr (mv Primrec.id (const storedStart)))

theorem a_comp : Computable F.a := by
  have hi := F.codes.inj F.codes.prior F.codes.epsilon
  have hu := (F.codes.exp.pr rat_inv).pr (vscale Primrec.id (const storedStart))
  exact computed ((hi.pr₂ hu (Primrec₂.mk (mv fst snd))).eq fun e => by
    have ha := prior_stored (F.data e).fixed (fitted_pos (F.p e) (F.L e))
    rw [beforeStart_eq] at ha
    exact ha.symm)

theorem g_comp : Computable F.g := by
  have hr := Computable₂.comp signed_pr.to_comp F.steps (Computable.const 0)
  have hv := computed (F.codes.ret F.codes.root F.codes.epsilon)
  exact ((vm fst snd).to_comp.comp (hr.pair hv)).of_eq fun e => (sign_zero_eq (F.C e) _).symm

theorem f_comp : Computable F.f := by
  have hw := weight_pr.to_comp.comp F.steps
  have hr := signed_pr.to_comp.comp F.steps hw
  have hv := computed (F.codes.ret F.codes.root F.codes.epsilon)
  have hh := (vm fst snd).to_comp.comp (hr.pair hv)
  exact ((vscale (rat_inv.comp fst) snd).to_comp.comp (hw.pair hh)).of_eq fun e =>
    (sign_one_eq (F.C e) _).symm

end SignFamily

end PolyCircuit
end OpenLoop
end
