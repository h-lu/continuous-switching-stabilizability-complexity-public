module

public import OpenSwitch.Proofs.Quantify

/-!
Convert calculations on bit strings to the frozen notions of polynomial functions and decision
procedures.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

namespace Fast
variable {l : ι → Bits}
theorem len (h : Fast c l) : Works c fun i => (l i).length := h.length

theorem drop (h : Fast c l) (j : Works c u) : Fast c fun i => (l i).drop (u i) := by
  refine Fast.iter (n := u) (u := fun i j => (l i).drop j) j.fast h
    ((h.size.sub Sigma.fst).mono fun _ => by simp) ?_
  let w := fun z : Stage u => (l z.1).drop z.2.val
  exact (Fast.self w).tail.eq fun _ => List.tail_drop

theorem get (h : Fast c l) (j : Works c u) (hj : ∀ i, u i < (l i).length) :
    Works c fun i => (l i)[u i]'(hj i) := by
  refine ((h.drop j).observe bit).eq ?_
  intro i
  simp [bit,List.getElem?_eq_getElem (hj i)]
  rfl

theorem unpack (h : Fast c l) : Works c l := by
  refine Works.build h.len ?_
  intro d hd hj
  exact (h.along Sigma.fst hd).get hj fun z => z.2.isLt

end Fast

namespace Works
theorem raw {l : ι → Bits} (h : Works c l) : Fast c l := by
  have hh : Works c (fun i => Blob.mk ((l i).take (l i).length)) := by
    refine iterate (fun i j => Blob.mk ((l i).take j)) h.length
      (by simp only [List.take_zero]; exact const _) h.length.bound
      (fun _ _ _ => by simp) ?_
    intro d hd hj ha
    have hx := (h.along Sigma.fst hd).get hj fun z => z.2.isLt
    refine (ha.fast.append hx.fast).blob.eq fun z => ?_
    rw [List.take_succ_eq_append_getElem z.2.isLt]
    rfl
  simp only [List.take_length] at hh
  exact hh.fast

theorem poly {l : Bits → Bits} (h : Works write l) : Poly l :=
  (h.along id (Fast.self id).unpack.fast).raw.poly

theorem decideP {L : Lang} (h : Tests write L) : InP L :=
  ⟨_,(h.dec.along id (Fast.self id).unpack.fast).fast.poly,fun _ => decide_eq_true_iff.symm⟩

theorem sameBits {l r : ι → Bits} (h : Works c l) (k : Works c r) :
    Tests c fun i => l i = r i := by
  refine ((h.length.same k.length).and (Tests.forallLt
    (P := fun i j => (l i).getD j false = (r i).getD j false) h.length ?_)).iff ?_
  · intro d hd hj
    exact ((h.along Sigma.fst hd).getD hj (const false)).sameBit
      ((k.along Sigma.fst hd).getD hj (const false))
  · intro i
    refine ⟨fun ⟨he,hj⟩ => List.ext_getElem he fun j h1 h2 => ?_,fun he => by simp [he]⟩
    simpa only [List.getD_eq_getElem _ _ h1,List.getD_eq_getElem _ _ h2] using hj j h1

theorem frame {l : ι → Bits} (h : Works c l) : Works c fun i => OpenLoop.frame (l i) :=
  ((h.length.replicate (const true)).append (const [false])).append h

theorem finSum {n : ι → ℕ} (h : Works c n) {F : ∀ i, Fin (n i) → ℕ}
    (hk : ∀ (d : Stage n → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Works d (fun z => F z.1 z.2)) :
    Works c fun i => ∑ j, F i j := h.sumFin hk

theorem countFin {n : ι → ℕ} (h : Works c n) {P : ∀ i, Fin (n i) → Prop}
    [∀ i j, Decidable (P i j)]
    (hk : ∀ (d : Stage n → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Tests d (fun z => P z.1 z.2)) :
    Works c fun i => (Finset.univ.filter (P i)).card := by
  refine (h.sumFin (F := fun i j => if P i j then 1 else 0)
    (fun d hd hj => (hk d hd hj).ite (const 1) (const 0))).eq fun i => ?_
  simp

theorem recover (h : Works c u) (f : ι → ℕ) (hl : ∀ i, f i < u i)
    (hk : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Tests d (fun z => z.2.val = f z.1)) : Works c f := by
  refine (h.sumFin (F := fun i j => if j.val = f i then j.val else 0)
    (fun d hd hj => (hk d hd hj).ite hj (const 0))).eq fun i => ?_
  let j : Fin (u i) := ⟨f i,hl i⟩
  have he (a : Fin (u i)) : a.val = f i ↔ a = j := ⟨fun h => Fin.ext h,by rintro rfl; rfl⟩
  simp [he,j]

end Works

theorem Tests.inP {L : Lang} (h : Tests write L) : InP L := Works.decideP h

end OpenLoop.Timed
end
