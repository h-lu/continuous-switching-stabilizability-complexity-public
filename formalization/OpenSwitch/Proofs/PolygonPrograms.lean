module

public import OpenSwitch.Proofs.FitProgram

/-!
Combine preset selection and scale fitting while preserving the separate specifications of both
programs.

The selection program depends only on the planar input and the lower bound on the gain. The
fitting program takes that recorded data together with a requested jump bound. Its correctness
applies to any preset satisfying the hypotheses, so the quantifier order also holds for
externally supplied data.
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

def makeCircuit (A : Table m 2) (L : ℚ) (K : ℕ) :=
  circuit (makePreset A K) (fitted (makePreset A K) L)

def FitCode (fit : Bits → Bits) := ∀ {m n h : ℕ} (A : Table m 2) (D : ℚ) (P : Preset m n h) (L : ℚ),
  fit (encode A ++ ratCode D ++ presetCode P ++ ratCode L) =
    ratCode (fitted P L) ++ circuitCode (circuit P (fitted P L))

def MakeCode (f : Bits → Bits) := ∀ {m : ℕ} (A : Table m 2) (D L : ℚ) (K : ℕ),
  f (encode A ++ ratCode D ++ ratCode L ++ natCode K) = circuitCode (makeCircuit A L K)

def payload (q : Request) := presetCode q.data ++ ratCode q.L

theorem fit_exists : ∃ fit, Computable fit ∧ FitCode fit := by
  have h : Recorded payload id := ⟨_,payload_pr.to_comp,read_payload⟩
  obtain ⟨f,hf,he⟩ := (h.epsilon.pr ratCode_pr).append (h.output h.epsilon)
  have hp := snd.comp (readRat_pr.comp (snd.comp (Stream.table_pr 2)))
  refine ⟨_,hf.comp hp.to_comp,?_⟩
  intro m n h A D P L
  simp only [List.append_assoc,Stream.table_read,readRat_code]
  exact he ⟨m,n,h,P,L⟩

def combine (fit : Bits → Bits) (x : Bits) : Bits :=
  let t := Stream.table 2 x
  let d := readRat t.2
  let l := readRat d.2
  let k := (readNat l.2).1
  let a := natCode t.1.length ++ natCode 2 ++ putList rectCode t.1 ++ ratCode d.1
  (readRat (fit (a ++ chooseProgram (a ++ natCode k) ++ ratCode l.1))).2

theorem combine_comp {fit : Bits → Bits} (hf : Computable fit) : Computable (combine fit) := by
  have ht := Stream.table_pr 2
  have hd := readRat_pr.comp (snd.comp ht)
  have hl := readRat_pr.comp (snd.comp hd)
  have hk := natCode_pr.comp (fst.comp (readNat_pr.comp (snd.comp hl)))
  have ha := list_append.comp (list_append.comp (list_append.comp
    (natCode_pr.comp (list_length.comp (fst.comp ht))) (const (natCode 2)))
    ((putList_pr Calc.rect_out).comp (fst.comp ht))) (ratCode_pr.comp (fst.comp hd))
  have hp := choose_comp.comp (list_append.comp ha hk).to_comp
  exact (snd.comp readRat_pr).to_comp.comp (hf.comp (Computable.list_append.comp
    (Computable.list_append.comp ha.to_comp hp) (ratCode_pr.comp (fst.comp hl)).to_comp))

theorem combine_eq {fit : Bits → Bits} (hf : FitCode fit) : MakeCode (combine fit) := by
  intro m A D L K
  have hn := readNat_code K []
  rw [List.append_nil] at hn
  have ha : natCode m ++ natCode 2 ++ putList rectCode (List.ofFn A) = encode A := by
    simp only [putList,List.map_ofFn,Function.comp_def,encode]
  simp only [List.append_assoc]
  simp only [combine,Stream.table_read,readRat_code,hn,List.length_ofFn,ha,choose_ok,hf _ _ _ _,makeCircuit]

theorem programs : ∃ f fit, Computable f ∧ Computable fit ∧ FitCode fit ∧ MakeCode f :=
  let ⟨_,hf,he⟩ := fit_exists
  ⟨_,_,combine_comp hf,hf,he,combine_eq he⟩

theorem make_good (A : Table m 2) (hd : 0 < D) (he : D < 1)
    (hs : ∀ i, PlanarSpectrum (A i) D) (K : ℕ) {L : ℚ} (hl : 0 < L) :
    K ≤ (makeCircuit A L K).G ∧ HasLayout (makeCircuit A L K) ∧ Polygon A (makeCircuit A L K) L := by
  obtain ⟨hk,ha,ht⟩ := chosen_spec A hd he hs K
  have hp := fitted_pos (makePreset A K) L
  exact ⟨hk,has_layout ha (setup_centered _ _ _) hp,polygon ha ht (Rat.cast_pos.mpr hl) le_rfl⟩

end PolyCircuit
end OpenLoop
end
