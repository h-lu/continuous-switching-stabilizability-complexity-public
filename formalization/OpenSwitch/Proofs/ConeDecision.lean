module

public import OpenSwitch.Proofs.ConeObstruction
public import OpenSwitch.Proofs.FiveHard

/-!
Reduce the complement of halting to the promised tests, with or without the explicit cone.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


theorem no_promise {yes no : Lang} {f : ℕ → Bits} {P : ℕ → Prop} (hp : ¬ ComputablePred P)
    (hf : Computable f) (hy : ∀ e, P e → yes (f e)) (hn : ∀ e, ¬ P e → no (f e)) :
    ¬ PromiseTest yes no := by
  rintro ⟨test,ht,hty,htn⟩
  apply hp
  refine ⟨inferInstance,(ht.comp hf).of_eq_tot ?_⟩
  intro e
  by_cases h : P e
  · simpa [h] using hty _ (hy _ h)
  · simpa [h] using htn _ (hn _ h)

theorem nonhalt_not_computable : ¬ ComputablePred (fun e => ¬ Halt e) := by
  intro h
  exact halt_complete.2.1 (h.not.of_eq fun _ => not_not)

namespace ConeProof

variable {T : ℕ → Table m 5} {U : Fin n → Embed}

theorem sign_reduction (hm : 0 < m) (hc : CommonPolygon T U) (hl : LowReduction T) (e : ℕ) :
    ¬ Halt e ↔ ConeWitness (realize (T e)) := by
  have h := obstruction hm (by decide) hc.1 (hc.2.2 e) .listed
  rw [(((hl.2 e).2.2.2 .free trivial).2 .listed).1,stable_iff_optimal hm (c := .free) trivial,not_lt]
  exact h.1

theorem undecidable (hm : 0 < m) (hc : CommonPolygon T U) (hl : LowReduction T) :
    ¬ PromiseTest (properSide m id) (properSide m Not) ∧
    ∀ supplied : Bool, ¬ PromiseTest (coneSide m supplied id) (coneSide m supplied Not) := by
  have hh := sign_reduction hm hc hl
  constructor
  · apply no_promise nonhalt_not_computable (f := fun e => encode (T e)) hl.1
    · exact fun e he => ⟨_,rfl,⟨_,hc.1,hc.2.2 e⟩,(hh e).mp he⟩
    · exact fun e he => ⟨_,rfl,⟨_,hc.1,hc.2.2 e⟩,mt (hh e).mpr he⟩
  intro supplied
  have he : Computable (fun e => if supplied then withCone (T e) U else encode (T e)) := by
    cases supplied
    · exact hl.1
    exact Computable.list_append.comp
      (Computable.list_append.comp hl.1 (Computable.const _)) (Computable.const _)
  apply no_promise nonhalt_not_computable he
  · exact fun e hn => ⟨T e,n,U,rfl,hc.1,hc.2.2 e,(hh e).mp hn⟩
  · exact fun e hn => ⟨T e,n,U,rfl,hc.1,hc.2.2 e,mt (hh e).mpr hn⟩

end ConeProof

end OpenLoop
end
