module

public import OpenSwitch.Proofs.FractionTime

/-!
Read a bounded list of coded values with control of the unconsumed input and output length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

theorem Bin.cap (h : Bin c u) (k : Works c v) : Works c fun i => min (u i) (v i) := by
  refine k.succ.recover _ (fun _ => Nat.lt_succ_of_le (min_le_right ..)) ?_
  intro d hd hj
  have hw := k.along Sigma.fst hd
  have hy := h.along Sigma.fst hd
  refine (((hj.bin.same hy).and (hj.le hw)).or
    ((hj.same hw).and (hj.bin.le hy))).iff fun i => ?_
  omega

@[simp] theorem wt_bits (s : Bits) : weight s = 3*s.length := by
  induction s <;> simp; omega

omit [Glyph α] in
theorem readMore_succ {r : Bits → α × Bits} (s : Bits) (j : ℕ) :
    readMany r (j+1) s = readMore r (readMany r j s) := Function.iterate_succ_apply' _ _ _

omit [Glyph α] in
theorem readMany_length {r : Bits → α × Bits} (hl : ∀ s, (r s).2.length ≤ s.length)
    (j : ℕ) (s : Bits) : (readMany r j s).2.length ≤ s.length := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [readMore_succ]; exact (hl _).trans ih

theorem readMany_size {r : Bits → α × Bits} {s : Bits}
    (hl : ∀ s, (r s).2.length ≤ s.length)
    {b : ℕ} (hs : ∀ v : Bits, v.length ≤ s.length → weight (r v).1 ≤ b)
    (j : ℕ) : weight (readMany r j s).1 ≤ j*(2*b+1) := by
  induction j with
  | zero => simp [readMany]
  | succ j ih =>
    have hv := hs _ (readMany_length hl j s)
    rw [readMore_succ,Nat.succ_mul]
    simp only [readMore,wt_append,wt_cons,wt_nil]
    omega

def Reads (c : ι → Bits) (r : ι → Bits → α × Bits) : Prop :=
  (∀ i s, (r i s).2.length ≤ s.length) ∧
  ∀ {κ : Type} {d : κ → Bits} (f : κ → ι) {s : κ → Bits}, Fast d (fun i => c (f i)) →
    Works d s → Works d (fun i => r (f i) (s i))

namespace Reads
variable {r : ι → Bits → α × Bits} {s : ι → Bits}
theorem manyWorks (hr : Reads c r) (hn : Works c u) (hs : Works c s) :
    Works c fun i => readMany (r i) (u i) (s i) := by
  let C (z : ι × Bits) := join (c z.1) (write z.2)
  have hp : Fast C (fun z => c z.1) ∧ Works C (fun z => z.2) :=
    ⟨(Fast.projections _ (fun z : ι × Bits => write z.2)).1,
      (Fast.projections (fun z : ι × Bits => c z.1) _).2.1⟩
  obtain ⟨p,hp⟩ := (hr.2 Prod.fst hp.1 hp.2).fst.size
  let M (i : ι) := 2*(c i).length+1+weight (s i)
  have hM : Small (fun i => (c i).length) M :=
    (((Small.const 2).mul (Small.refl _)).add (Small.const 1)).add hs.size
  have hL := ((Small.const 2).mul (hn.bound.mul
    (((Small.const 2).mul (hM.eval p)).add (Small.const 1)))).add (Small.const 1)
  refine Works.iterate (fun i j => readMany (r i) j (s i)) hn ((Works.const []).pair hs)
    (hL.add hs.size) ?_ ?_
  · intro i j hj
    let v := readMany (r i) j (s i)
    have hz : weight v.2 ≤ weight (s i) := by
      rw [wt_bits,wt_bits]
      exact Nat.mul_le_mul_left _ (readMany_length (hr.1 i) j _)
    have hw : weight v.1 ≤ u i * (2*p.eval (M i)+1) := by
      refine (readMany_size (hr.1 i) (b := p.eval (M i)) ?_ j).trans (Nat.mul_le_mul_right _ hj)
      intro a ha
      refine (hp (i,a)).trans (eval_le _ ?_)
      simp only [C,M,join_length]
      exact Nat.add_le_add_left (show weight a ≤ weight (s i) by simp [ha]) _
    change weight v ≤ _
    rw [show v = (v.1,v.2) from rfl,wt_pair]
    omega
  · intro d hd _ ha
    have ht := hr.2 Sigma.fst hd ha.snd
    refine ((ha.fst.append ht.fst.singleton).pair ht.snd).eq fun z => ?_
    rw [readMore_succ]; rfl

theorem many (hr : Reads c r) (hn : Works c u) : Reads c fun i => readMany (r i) (u i) := by
  refine ⟨fun i => readMany_length (hr.1 i) _,?_⟩
  intro κ d f s hd hs
  have ht : Reads d (fun j => r (f j)) :=
    ⟨fun j => hr.1 _,fun {_ _} g {_} h x => hr.2 (fun j => f (g j)) (h.trans (hd.sub g)) x⟩
  exact ht.manyWorks (hn.along f hd) hs

theorem frac (c : ι → Bits) : Reads c fun _ => readRat :=
  ⟨fun _ s => by simp [readRat,readInt,readNat],fun {_ _} _ {_} _ h => h.readFraction⟩
end Reads

end OpenLoop.Timed
end
