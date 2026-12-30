module

public import OpenSwitch.Proofs.StaticFormula

/-!
Construct the existential formula for a convex combination and its annihilating chain in
polynomial time.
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
variable {x y z : ι → ℕ}

namespace Works

theorem simplexForm (h : Works c m) : Works c fun i => ExactReal.simplexForm (m i) := by
  unfold ExactReal.simplexForm
  refine (h.every ?_).both ((h.total ?_).equal (const _))
  · intro e _ ha
    exact ((slot 0 ha (const 0) (const 0)).less (const _)).deny
  · intro e _ ha; exact slot 0 ha (const 0) (const 0)

theorem initialCell (h : Works c x) (l : Works c y) :
    Works c fun i => ExactReal.initialCell (x i) (y i) :=
  ((slot 4 (const 0) h l).equal ((h.same l).ite (const 1) (const 0)).atomZ).both
    ((slot 5 (const 0) h l).equal (const _))

theorem terminalCell (hd : Works c d) (h : Works c x) (l : Works c y) :
    Works c fun i => ExactReal.terminalCell (d i) (x i) (y i) :=
  ((slot 4 hd h l).equal (const _)).both ((slot 5 hd h l).equal (const _))

theorem blended (hm : Works c m) (h : Works c x) (l : Works c y) :
    Works c fun i => ExactReal.total (fun a : Fin (m i) => weighted a (x i) (y i)) := by
  refine hm.total ?_
  intro e he ha
  exact slot 1 ha (h.along Sigma.fst he) (l.along Sigma.fst he)

theorem transition (hm : Works c m) (hd : Works c d) (ht : Works c z)
    {a b : ∀ i, Fin (d i)} (hi : Works c fun i => (a i).val) (hj : Works c fun i => (b i).val) :
    Works c fun i => ExactReal.transition (blend (m i) (d i)) (z i) (a i) (b i) := by
  have hr : Works c fun i => productR (blend (m i) (d i)) (z i) (a i) (b i) := by
    unfold productR
    refine hd.total ?_
    intro e he hk
    exact ((hm.along Sigma.fst he).blended (hi.along Sigma.fst he) hk).times
      (slot 4 (ht.along Sigma.fst he) hk (hj.along Sigma.fst he))
  have hs : Works c fun i => productI (blend (m i) (d i)) (z i) (a i) (b i) := by
    unfold productI
    refine hd.total ?_
    intro e he hk
    exact ((hm.along Sigma.fst he).blended (hi.along Sigma.fst he) hk).times
      (slot 5 (ht.along Sigma.fst he) hk (hj.along Sigma.fst he))
  have hx := slot 2 ht (const 0) (const 0)
  have hy := slot 3 ht (const 0) (const 0)
  have hu := slot 4 ht hi hj
  have hv := slot 5 ht hi hj
  exact ((slot 4 ht.succ hi hj).equal (hr.subtract ((hx.times hu).subtract (hy.times hv)))).both
    ((slot 5 ht.succ hi hj).equal (hs.subtract ((hx.times hv).plus (hy.times hu))))

theorem chainForm (hm : Works c m) (hd : Works c d) :
    Works c fun i => ExactReal.chainForm (blend (m i) (d i)) := by
  unfold ExactReal.chainForm
  refine (hd.every ?_).both ((hd.every ?_).both (hd.every ?_))
  · intro e he hi
    refine (hd.along Sigma.fst he).every ?_
    intro f hf hj
    exact (hi.along Sigma.fst hf).initialCell hj
  · intro e he hi
    have hh := hd.along Sigma.fst he
    refine hh.every ?_
    intro f hf hj
    exact (hh.along Sigma.fst hf).terminalCell (hi.along Sigma.fst hf) hj
  · intro e he ht
    have hh := hd.along Sigma.fst he
    refine ((slot 2 ht (const 0) (const 0)).less (const _)).both (hh.every ?_)
    intro f hf hi
    have hv := hh.along Sigma.fst hf
    refine hv.every ?_
    intro g hg hj
    exact transition (((hm.along Sigma.fst he).along Sigma.fst hf).along Sigma.fst hg)
      (hv.along Sigma.fst hg) ((ht.along Sigma.fst hf).along Sigma.fst hg)
      (a := fun z => z.1.2) (b := Sigma.snd) (hi.along Sigma.fst hg) hj

theorem scales {q : ι → ℚ} (h : Works c q) (hx : Works c x) (hy : Works c y) (hz : Works c z) :
    Works c fun i => ExactReal.scales (q i) (x i) (y i) (z i) :=
  ((natInt h.den).atomZ.times (slot 1 hx hy hz)).equal
    (h.num.atomZ.times (slot 0 hx (const 0) (const 0)))
end Works

theorem TableTime.bind (h : TableTime c L) : Works c fun i => bindTable (L i) := by
  unfold bindTable
  refine h.modes.every ?_
  intro e he ht
  have hh := h.along Sigma.fst he
  refine hh.dim.every ?_
  intro f hf hi
  have hv := hh.along Sigma.fst hf
  refine hv.dim.every ?_
  intro g hg hj
  have ha := (ht.along Sigma.fst hf).along Sigma.fst hg
  have hb := hi.along Sigma.fst hg
  exact ((hv.along Sigma.fst hg).cell (a := fun z => z.1.1.2) (b := fun z => z.1.2)
    (e := Sigma.snd) ha hb hj).scales ha hb hj

theorem TableTime.staticForm (h : TableTime c L) : Works c fun i => ExactReal.staticForm (L i) :=
  h.modes.simplexForm.both (h.bind.both (h.modes.chainForm h.dim))

end OpenLoop.Timed
end
