module

public import OpenSwitch.Proofs.SignProgram
public import OpenSwitch.Proofs.SignLift
public import OpenSwitch.Proofs.LetterComputation

/-!
Assemble the computable family for the strict sign test and both Lie algebra conclusions.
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

structure SignFamily where
  m : ℕ
  K : ℕ
  D : ℚ
  R : ℚ
  A : ℕ → Table m 2
  c : ℕ → ℚ
  δ : ℕ → ℚ
  n : ℕ → ℕ
  h : ℕ → ℕ
  p : ∀ e, Preset (m+1) (n e) (h e)
  L : ℕ → ℚ
  H : ℕ → ℚ
  N : ℕ
  size_pos : 0 < m
  source : SeparationLetters D R A c
  steps : Computable δ
  record : Recorded id (fun e => ⟨_,_,_,p e,L e⟩)
  width : ∀ e, h e ≤ K
  layout : ∀ e, HasLayout (signBuild (p e) (L e))
  data : ∀ e, SignData D R (release D (c e) (δ e) (A e)) (p e) N (H e) (L e) (δ e) e

theorem sign_family {A : ℕ → Table m 2} {c : ℕ → ℚ} {R : ℚ} (hm : 0 < m)
    (h : SeparationLetters D R A c) : Nonempty SignFamily := by
  obtain ⟨_,_,hf⟩ := h.2.2
  have hc := EffectiveRat.iff.mp h.2.1
  have hn (e) := (hf e (1/2) (by norm_num) le_rfl).1
  have hu (e) := spacing_spec (N := vertexBound (m+1)) (high_one (A e) D (c e)) (hn e)
  have ht (e) := (hf e (smallStep (A e) D (c e)) (hu e).1 (hu e).2.1).2.2
  have hg (e) := sign_data (hn e) (ht e).1 (ht e).2
  refine ⟨⟨m,slotBound (m+1),D,R,A,c,_,_,_,fun e => signPreset (A e) D (c e),fun e => signCost (A e) D (c e),fun e => highCap (A e) D (c e),
    vertexBound (m+1),hm,h,small_comp D h.1 hc,sign_record D h.1 hc,?_,?_,hg⟩⟩
  · exact fun e => sign_count (hn e) (ht e).1
  · exact fun e => has_layout (hg e).fixed (setup_centered _ _ _) (fitted_pos _ _)

theorem has_family : Nonempty SignFamily := by
  obtain ⟨_,_,G,S,φ,_,hφ,hg,he⟩ := Letters.letter_source
  exact sign_family (Letters.Equipment.size_pos G) (S.separation hφ hg he)

namespace SignFamily
variable (F : SignFamily)

def q (e : ℕ) : Request := ⟨_,_,_,F.p e,F.L e⟩

abbrev C (e : ℕ) : Circuit (F.n e) (F.h e) := signBuild (F.q e).data (F.q e).L

theorem program : Computable (fun e => circuitCode (F.C e)) :=
  computed (F.record.output F.record.epsilon)

theorem jumps (e) : JumpBounds (F.C e) 1 := (F.data e).poly.2.1
theorem test (e) : SignTest (F.C e) (F.δ e) e := (F.data e).test
theorem lie (e) : SignLie (F.C e) (F.δ e) := sign_lie (F.jumps e) (F.test e)

end SignFamily

theorem sign_source :
    CompleteNat Halt ∧
    ∃ (D R : ℚ) (m K : ℕ) (A : ℕ → Table m 2) (c δ : ℕ → ℚ)
      (n h : ℕ → ℕ) (C : ∀ e, Circuit (n e) (h e)),
      0 < m ∧ SeparationLetters D R A c ∧ EffectiveRat δ ∧
      Computable (fun e => circuitCode (C e)) ∧
      ∀ e, 0 < δ e ∧ δ e ≤ 1/2 ∧ h e ≤ K ∧ HasLayout (C e) ∧
        Polygon (release D (c e) (δ e) (A e)) (C e) 1 ∧
        SignTest (C e) (δ e) e ∧ SignLie (C e) (δ e) := by
  obtain ⟨F⟩ := has_family
  exact ⟨halt_complete,F.D,F.R,F.m,F.K,F.A,F.c,F.δ,F.n,F.h,F.C,F.size_pos,F.source,
    EffectiveRat.iff.mpr F.steps,F.program,fun e => ⟨(F.data e).pos,(F.data e).half,
      F.width e,F.layout e,(F.data e).poly,F.test e,F.lie e⟩⟩

end PolyCircuit
end OpenLoop
end
