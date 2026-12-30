module

public import OpenSwitch.Proofs.NetSquare

/-!
Compute sparse polynomial operations, the variable list and the sum of squares in polynomial
time.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Timed.Works
open StrictReal
variable {ι α β : Type} [Glyph α] [Glyph β] {c : ι → Bits} {l : ι → List α}

theorem flatMap (h : Works c l) (F : ι → α → List β)
    (hk : ∀ (d : Stage (fun i => (l i).length) → Bits), Fast d (fun z => c z.1) →
      Works d (fun z => (l z.1).get z.2) →
      Works d (fun z => F z.1 ((l z.1).get z.2))) :
    Works c fun i => (l i).flatMap (F i) := by
  simpa only [List.flatMap_def] using (h.map F hk).flatten

theorem locate {s : ι → List Address} {x : ι → Address} (h : Works c s) (k : Works c x) :
    Works c fun i => (s i).idxOf (x i) := by
  let a (i : ι) (j : ℕ) := ((s i).drop ((s i).length-j)).idxOf (x i)
  suffices H : Works c (fun i => a i (s i).length) by simpa [a] using H
  refine iterate a h.length (by simp [a]; exact const _) h.length.bound ?_ ?_
  · intro i j _
    rw [wt_nat]
    exact List.idxOf_le_length.trans (by simp)
  intro d hd hj ha
  have hs := h.along Sigma.fst hd
  have hx := k.along Sigma.fst hd
  have he (z : Stage (fun i => (s i).length)) : (s z.1).length-(z.2.val+1) < (s z.1).length := by
    have hz : z.2.val < (s z.1).length := z.2.isLt; omega
  have hg := hs.get (hs.length.minus hj.succ) he
  refine (((hg.fst.same hx.fst).and (hg.snd.sameBits hx.snd)).ite (const 0) ha.succ).eq fun z => ?_
  dsimp only [a,List.get_eq_getElem]
  rw [List.drop_eq_getElem_cons (he z),List.idxOf_cons]
  have ht : (s z.1).length-(z.2.val+1)+1 = (s z.1).length-z.2.val := by
    have hz : z.2.val < (s z.1).length := z.2.isLt; omega
  simp only [ht,beq_iff_eq,Prod.ext_iff]

variable {P Q : ι → SumR α} {z : ι → ℤ}
theorem prodR (h : Works c P) (g : Works c Q) :
    Works c fun i => StrictReal.prodR (P i) (Q i) := by
  unfold StrictReal.prodR
  refine h.flatMap _ ?_
  intro d hd ht
  refine (g.along Sigma.fst hd).map _ ?_
  intro e he hu
  have hv := ht.along Sigma.fst he
  exact (hv.fst.zmul hu.fst).pair (hv.snd.append hu.snd)
theorem sqR (h : Works c P) : Works c fun i => StrictReal.sqR (P i) := h.prodR h
theorem scl (hz : Works c z) (h : Works c P) :
    Works c fun i => StrictReal.scl (z i) (P i) :=
  ((hz.pair (const ([] : List α))).singleton).prodR h
theorem diffR (h : Works c P) (g : Works c Q) :
    Works c fun i => StrictReal.diffR (P i) (Q i) := h.append ((const (-1 : ℤ)).scl g)
theorem varR {x : ι → α} (h : Works c x) : Works c fun i => StrictReal.varR (x i) :=
  ((const (1 : ℤ)).pair h.singleton).singleton
theorem support {N : ι → Net} (h : Works c N) : Works c fun i => StrictReal.support (N i) :=
  (h.flatten.map (fun _ => Prod.snd) fun _ _ hu => hu.snd).flatten

theorem quartic {N : ι → Net} (h : Works c N) : Works c fun i => StrictReal.quartic (N i) := by
  unfold StrictReal.quartic
  refine h.flatMap _ ?_
  intro d hd hp
  have hs := h.support.along Sigma.fst hd
  apply Works.sqR
  unfold revar
  refine hp.map _ ?_
  intro e he ht
  refine ht.fst.pair (ht.snd.map _ ?_)
  intro b hb hi
  exact ((hs.along Sigma.fst he).along Sigma.fst hb).locate hi
end Timed.Works

end OpenLoop
end
