module

public import OpenSwitch.Proofs.ConvertGraph

/-!
Check graph syntax and independent-set certificates and realize the verifier in polynomial
time.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ : Type} {c : ι → Bits} {n j : ι → ℕ} {G : ∀ i, Graph (n i)}
  {M : ∀ i, RatMat (n i)} {a b : ι → ℚ} {r : ι → RawTable}

def marked (w : Bits) (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => w.getD i.val false = true

def verifies {n : ℕ} (G : Graph n) (j : ℕ) (w : Bits) :=
  j ≤ (marked w n).card ∧
    ∀ a b : Fin n, w.getD a.val false = true → w.getD b.val false = true →
      a.val ≠ b.val → G a b = false

theorem verifies_iff {n j : ℕ} {G : Graph n} {w : Bits} :
    verifies G j w ↔ j ≤ (marked w n).card ∧ Independent G (marked w n) := by
  unfold verifies Independent
  simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,Fin.ext_iff]
  exact and_congr_right fun _ => ⟨fun h i hi k => h i k hi,fun h i k hi => h i hi k⟩

theorem certificate_iff {n j b : ℕ} (G : Graph n) (hb : n ≤ b) :
    j ≤ alpha G ↔ ∃ w : Bits, w.length ≤ b ∧ verifies G j w := by
  constructor
  · intro h
    obtain ⟨S,hs,hc⟩ := maximum_set G
    let w := List.ofFn fun i : Fin n => decide (i ∈ S)
    have he : marked w n = S := by
      ext i
      simp [marked,w]
    refine ⟨w,by simpa [w],verifies_iff.mpr ?_⟩
    rw [he,hc]; exact ⟨h,hs⟩
  · rintro ⟨w,_,hw⟩
    obtain ⟨hj,hs⟩ := verifies_iff.mp hw
    exact hj.trans hs.le_alpha

namespace GraphTime

theorem simple (h : GraphTime c G) : Tests c fun i => Simple (G i) := by
  unfold Simple
  refine Tests.and (Tests.allFin h.len ?_) (Tests.allFin h.len ?_)
  · intro d hd hj
    exact ((h.along Sigma.fst hd).get (x := Sigma.snd) (y := Sigma.snd) hj hj).sameBit
      (Works.const false)
  intro d hd hj
  have hg := h.along Sigma.fst hd
  refine Tests.allFin hg.len ?_
  intro e he hk
  have hw := hg.along Sigma.fst he
  have hi := hj.along Sigma.fst he
  exact (hw.get (x := fun z => z.1.2) (y := Sigma.snd) hi hk).sameBit
    (hw.get (x := Sigma.snd) (y := fun z => z.1.2) hk hi)

theorem check {w : ι → Bits} (h : GraphTime c G) (hj : Works c j) (hw : Works c w) :
    Tests c fun i => verifies (G i) (j i) (w i) := by
  have hm : Works c fun i => (marked (w i) (n i)).card :=
    h.len.countFin (P := fun i a => (w i).getD a.val false = true)
      fun _ hd hx => ((hw.along Sigma.fst hd).getD hx (Works.const false)).truth
  unfold verifies
  refine (hj.le hm).and (Tests.allFin h.len ?_)
  intro d hd hx
  have hg := h.along Sigma.fst hd
  refine Tests.allFin hg.len ?_
  intro e he hy
  have hv := (hw.along Sigma.fst hd).along Sigma.fst he
  have hi := hx.along Sigma.fst he
  have hb := (hg.along Sigma.fst he).get (x := fun z => z.1.2) (y := Sigma.snd) hi hy
  exact (hv.getD hi (Works.const false)).truth.imp
    ((hv.getD hy (Works.const false)).truth.imp
      ((hi.same hy).not.imp (hb.sameBit (Works.const false))))

end GraphTime

def graphForm (w : Bits) (r : RawTable) :=
  Simple (recoverG r) ∧ 2 ≤ recoverJ r ∧ recoverJ r ≤ r.1 ∧
    w = encode (graphTable (recoverG r) (recoverJ r))

def graphCheck (w y : Bits) :=
  graphForm w (capped w) ∧ verifies (recoverG (capped w)) (recoverJ (capped w)) y

theorem checkGraphTime {w y : ι → Bits} (hw : Works c w) (hy : Works c y) :
    Tests c fun i => graphCheck (w i) (y i) := by
  have hr := hw.capped
  have hg := hr.recoverG
  have hj := hr.recoverJ
  exact (hg.simple.and (((Works.const 2).le hj).and ((hj.le hr.fst).and
    (hw.sameBits (hg.table hj).encode)))).and (hg.check hj hy)

theorem graphCertificate (u : Control) (w : Bits) :
    onGraphs (switching u .free) w ↔ ∃ y : Bits, y.length ≤ w.length ∧ graphCheck w y := by
  constructor
  · rintro ⟨n,j,G,hg,hj,hn,rfl,ha⟩
    have hp : 0 < n := by omega
    have hh := ((hg.test hp hj).2 u).mp ha
    obtain ⟨y,hy,hv⟩ := (certificate_iff G
      (encode_bound (graphTable G j) hp (Nat.succ_pos _)).1).mp hh
    refine ⟨y,hy,?_⟩
    unfold graphCheck graphForm
    rw [capped_encode _ hp (Nat.succ_pos _),j_raw hj hn,g_raw hg]
    exact ⟨⟨hg,hj,hn,rfl⟩,hv⟩
  · rintro ⟨y,_,⟨hg,hj,hn,he⟩,hy⟩
    have hh := (verifies_iff.mp hy).1.trans (verifies_iff.mp hy).2.le_alpha
    exact ⟨_,_,_,hg,hj,hn,he,((hg.test (by omega) hj).2 u).mpr hh⟩

theorem byCertificate {L : Lang} (P : Bits → Bits → Prop) (p : Cost)
    (h : ∀ {ι : Type} {c w y : ι → Bits}, Works c w → Works c y → Tests c (fun i => P (w i) (y i)))
    (he : ∀ w, L w ↔ ∃ y : Bits, y.length ≤ p.eval w.length ∧ P w y) : InNP L := by
  have hw := (Fast.self (id : Bits → Bits)).unpack
  have ht := (h hw.unframe hw.afterFrame).dec
  refine ⟨p,_,ht.fast.poly,fun s => (he s).trans (exists_congr fun y => and_congr_right fun _ => ?_)⟩
  have hu := unframe_id s y
  simp only [id_eq,decide_eq_true_eq]
  rw [(Prod.mk.inj hu).1,(Prod.mk.inj hu).2]

theorem graph_NP (u : Control) : InNP (onGraphs (switching u .free)) :=
  byCertificate graphCheck Polynomial.X checkGraphTime fun w => by
    rw [Polynomial.eval_X]; exact graphCertificate u w

end OpenLoop.Timed
end
