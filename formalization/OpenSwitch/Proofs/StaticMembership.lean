module

public import OpenSwitch.Proofs.FormulaBuild

/-!
Construct a polynomial-time reduction to the existential theory of the reals for both input
domains.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

variable {m d : ι → ℕ} {L : ∀ i, Table (m i) (d i)}

open ExactReal

theorem TableTime.metzler (h : TableTime c L) :
    Tests c fun i => MetzlerMinusOne (m i) (d i) (L i) := by
  unfold MetzlerMinusOne
  refine Tests.allFin h.modes ?_
  intro e he ht
  have hh := h.along Sigma.fst he
  refine Tests.and ?_ (Tests.allFin hh.dim ?_)
  · unfold Metzler
    refine Tests.allFin hh.dim ?_
    intro f hf hi
    have hv := hh.along Sigma.fst hf
    refine Tests.allFin hv.dim ?_
    intro g hg hj
    have ha := (ht.along Sigma.fst hf).along Sigma.fst hg
    have hb := hi.along Sigma.fst hg
    have hx := (hv.along Sigma.fst hg).cell (a := fun z => z.1.1.2)
      (b := fun z => z.1.2) (e := Sigma.snd) ha hb hj
    refine ((hb.same hj).not.imp ((Works.const 0).qle hx)).iff fun i => ?_
    simp [realize,realMat,Fin.ext_iff]
  · intro f hf hi
    exact ((hh.along Sigma.fst hf).cell (a := fun z => z.1.2) (b := Sigma.snd)
      (e := Sigma.snd) (ht.along Sigma.fst hf) hi hi).qeq (Works.const (-1))

def emitStatic (D : Problem) (w : Bits) : FormR :=
  let r := capped w
  if validInput w ∧ D r.1 r.2.1 (asTable r) then staticForm (asTable r)
  else .lt (.integer 0) (.integer 0)

theorem memberReal (D : Problem)
    (h : ∀ {ι : Type} {c : ι → Bits} {m d : ι → ℕ} {L : ∀ i, Table (m i) (d i)},
      TableTime c L → Tests c (fun i => D (m i) (d i) (L i))) :
    Karp (restricted D constantProblem) Sentence ETR := by
  have hw := Works.self Bits
  have ht := hw.capped.asTable
  have he : Works write (emitStatic D) :=
    (hw.valid.and (h ht)).ite ht.staticForm (Works.const (FormR.lt (.integer 0) (.integer 0)))
  refine ⟨_,he.formula.poly,fun w => ⟨⟨_,rfl⟩,?_⟩⟩
  rw [etr_code,restricted,valid_iff]
  simp only [emitStatic,constantProblem]
  split
  · next hh => simp only [hh.1,hh.2,true_and,static_iff]
  · next hh => simp only [holdsR,valueR,lt_self_iff_false,exists_false]; tauto

theorem memberStatic : Karp (language constantProblem) Sentence ETR := by
  have h := memberReal (fun _ _ _ => True) (fun _ => Tests.const True)
  simpa only [restricted,true_and] using h

theorem memberMetzler : Karp (restricted MetzlerMinusOne constantProblem) Sentence ETR :=
  memberReal _ TableTime.metzler

end OpenLoop.Timed
end
