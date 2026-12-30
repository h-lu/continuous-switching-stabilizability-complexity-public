module

public import OpenSwitch.Proofs.SignCodes

/-!
Construct the fitting request and the encoded sign circuit by total computations.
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

open Primrec

theorem computed {α β : Type} [Primcodable α] [Primcodable β] {f : α → β}
    (h : Coded id f) : Computable f :=
  let ⟨_,hg,he⟩ := h
  hg.of_eq he

theorem recorded_of {q : ℕ → Request} (hc : Computable (fun e => presetCode (q e).data))
    (hl : Computable (fun e => (q e).L)) : Recorded id q :=
  ⟨_,payload_pr.to_comp.comp (Computable.list_append.comp hc (ratCode_pr.to_comp.comp hl)),
    fun e => read_payload (q e)⟩

namespace Recorded

variable {ι α : Type} [Primcodable α] {c : ι → α} {q : ι → Request}
  {j : ∀ t, Fin (q t).n} {s : ∀ t, Fin (q t).h}

theorem mass (h : Recorded c q) (hs : Coded c (fun t => (s t).val))
    (hj : Coded c (fun t => (j t).val)) :
    Coded c (fun t => errorMass (q t).data (s t) (j t)) :=
  ((h.transfer hs hj 1).pr size_pr).pr₂ ((h.transfer hs hj (-1)).pr size_pr) rat_add

theorem sums (h : Recorded c q) (hs : Coded c (fun t => (s t).val)) :
    Coded c (fun t => ∑ j, errorMass (q t).data (s t) j) := by
  let d := fun t => (q t).n
  have hx := (h.lift d).mass (s := fun z : Σ t, Fin (d t) => s z.1) (j := Sigma.snd)
    (listed (d := d) hs) (Coded.self (stepped c d)).snd
  exact Coded.finite_sum (x := fun t j => errorMass (q t).data (s t) j) h.width hx

theorem cost (h : Recorded c q) : Coded c (fun t => budget (q t).data (q t).L) := by
  let d := fun t => (q t).h
  have h₁ := (h.lift d).sums (s := Sigma.snd) (Coded.self (stepped c d)).snd
  have hh := Coded.finite_sum (x := fun t s => ∑ j, errorMass (q t).data s j) h.count h₁
  exact ((Coded.const (16:ℚ)).pr₂ h.limit rat_mul).pr₂ hh rat_add

end Recorded

def signRequest (A : Table m 2) (D c : ℚ) : Request := ⟨_,_,_,signPreset A D c,signCost A D c⟩

variable {A : ℕ → Table m 2} {c : ℕ → ℚ}

theorem sign_record (D : ℚ) (ha : EffectiveTable A) (hc : Computable c) :
    Recorded id (fun e => signRequest (A e) D (c e)) := by
  have hp := setup_comp D ha hc
  have h := recorded_of (q := fun e => ⟨_,_,_,signPreset (A e) D (c e),highCap (A e) D (c e)⟩)
    hp (high_comp D ha hc).2
  exact recorded_of hp (computed h.cost)

theorem sign_program (D : ℚ) (ha : EffectiveTable A) (hc : Computable c) :
    Computable (fun e => circuitCode (signCircuit (A e) D (c e))) :=
  let h := sign_record D ha hc
  computed (h.output h.epsilon)

end PolyCircuit
end OpenLoop
end
