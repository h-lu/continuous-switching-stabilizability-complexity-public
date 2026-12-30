module

public import OpenSwitch.Proofs.Effective
public import OpenSwitch.Proofs.Universal
/-! Completeness from one total fixed-size reduction, including the shape test. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem sigma_of_halt {D P : Lang} (hp : ∀ w, P w → D w) (hre : REPred P)
    {f : ℕ → Bits} (hf : Computable f) (hd : ∀ e, D (f e)) (he : ∀ e, Halt e ↔ P (f e)) :
    SigmaComplete D P := by
  refine ⟨hp,hre,fun hc => halt_complete.2.1
    (ComputablePred.computable_of_manyOneReducible ⟨f,hf,he⟩ hc),fun Q hQ => ?_⟩
  obtain ⟨g,hg,h⟩ := halt_complete.2.2 Q hQ
  exact ⟨fun n => f (g n),hf.comp hg,fun n => ⟨hd _,(h n).trans (he _)⟩⟩

def keepShape (m d : ℕ) (s : Bits) :=
  if (parse s).1 = m ∧ (parse s).2.1 = d then s else []

theorem keepShape_pr (m d : ℕ) : Primrec (keepShape m d) :=
  Primrec.ite ((Primrec.eq.comp (Primrec.fst.comp parse_pr) (Primrec.const m)).and
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp parse_pr)) (Primrec.const d)))
    Primrec.id (Primrec.const _)

theorem nil_not_language (P : Problem) : ¬language P [] := by
  rintro ⟨m,d,L,_,_,he,_⟩
  simp [encode,natCode,frame] at he

theorem restricted_re (m d : ℕ) {P : Problem} (hp : REPred (language P)) :
    REPred (restricted (shape m d) P) := by
  have h : REPred (fun b => language P (keepShape m d b)) :=
    Partrec.comp hp (keepShape_pr m d).to_comp
  apply h.of_eq
  intro b
  constructor
  · intro hb
    unfold keepShape at hb
    split at hb
    · rename_i hh
      obtain ⟨k,l,L,hk,hl,rfl,hL⟩ := hb
      simp only [parse_code,rawTable] at hh
      exact ⟨k,l,L,hk,hl,rfl,hh,hL⟩
    · exact (nil_not_language _ hb).elim
  · rintro ⟨k,l,L,hk,hl,rfl,⟨rfl,rfl⟩,hL⟩
    simpa [keepShape,rawTable] using (language_encode P L hk hl).mpr hL

theorem complete_of_table {T : ℕ → Table m d} {P : Problem} (hm : 0 < m) (hd : 0 < d)
    (ht : EffectiveTable T) (h : ∀ e, Halt e ↔ P m d (T e)) (hp : REPred (language P)) :
    FixedComplete m d P ∧ SigmaComplete (domain (fun _ _ _ => True)) (language P) := by
  constructor
  · apply sigma_of_halt _ (restricted_re m d hp) ht
    · exact fun e => ⟨m,d,T e,hm,hd,rfl,rfl,rfl⟩
    · intro e
      rw [restricted,language_encode _ _ hm hd]
      exact (h e).trans ⟨fun hh => ⟨⟨rfl,rfl⟩,hh⟩,fun hh => hh.2⟩
    · rintro _ ⟨k,l,L,hk,hl,rfl,hL,_⟩
      exact ⟨k,l,L,hk,hl,rfl,hL⟩
  · apply sigma_of_halt _ hp ht
    · exact fun e => ⟨m,d,T e,hm,hd,rfl,trivial⟩
    · exact fun e => (h e).trans (language_encode _ _ hm hd).symm
    · rintro _ ⟨k,l,L,hk,hl,rfl,_⟩
      exact ⟨k,l,L,hk,hl,rfl,trivial⟩

theorem low_complete {T : ℕ → Table m d} (hm : 0 < m) (hd : 0 < d) (h : LowReduction T) :
    AllClocksComplete m d :=
  fun c hc he u => complete_of_table hm hd h.1
    (fun e => ((h.2 e).2.2.2 c hc |>.2 u).1) (Search.selected_re u hc he none)

end OpenLoop
end
