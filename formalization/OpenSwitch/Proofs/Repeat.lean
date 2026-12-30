module

public import OpenSwitch.Proofs.Glyph

/-!
Realize bounded iteration, arithmetic on lengths and propositional tests with polynomial cost.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

namespace Works

theorem iter {a : ι → ℕ → α} (hn : Works c u) (h₀ : Works c fun i => a i 0)
    (hs : Small (fun z : Interval u => (c z.1).length) (fun z => weight (a z.1 z.2.val)))
    (ht : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) →
      Works d (fun z => z.2.val) → Works d (fun z => a z.1 z.2.val) →
      Works d (fun z => a z.1 (z.2.val+1))) :
    Works c fun i => a i (u i) := by
  let state (i : ι) (j : ℕ) := (Blob.mk (c i),j,a i j)
  have hlen := (hn.bound.sub (fun z : Interval u => z.1)).mono
    (g := fun z => z.2.val) fun z => Nat.le_of_lt_succ z.2.isLt
  let C := fun z : Interval u => (c z.1).length
  have hz : Small C (fun z => weight (state z.1 z.2.val)) := by
    simp only [state,wt_pair,wt_blob,wt_nat]
    exact (((Small.const 2).mul (Small.refl C)).add (Small.const 1)).add
      ((((Small.const 2).mul hlen).add (Small.const 1)).add hs)
  have hst : Works c (fun i => state i (u i)) := by
    refine Fast.iter (n := u) (u := fun i j => write (state i j)) hn.fast
      ((Fast.start c).pair ((const 0).pair h₀)).fast hz ?_
    let d := fun z : Stage u => write (state z.1 z.2.val)
    have h : Works d (fun z => state z.1 z.2.val) := Fast.self d
    exact (h.fst.pair (h.snd.fst.succ.pair
      (ht d h.fst.fast h.snd.fst h.snd.snd))).fast
  exact hst.snd.snd

theorem iterate (a : ι → ℕ → α) (hn : Works c u) (h₀ : Works c fun i => a i 0)
    {t : ι → ℕ} (hsize : Small (fun i => (c i).length) t)
    (hs : ∀ i j, j ≤ u i → weight (a i j) ≤ t i)
    (ht : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) →
      Works d (fun z => z.2.val) → Works d (fun z => a z.1 z.2.val) →
      Works d (fun z => a z.1 (z.2.val+1))) :
    Works c fun i => a i (u i) :=
  hn.iter (a := a) h₀ ((hsize.sub Sigma.fst).mono fun z =>
    hs _ _ (Nat.le_of_lt_succ z.2.isLt)) ht

theorem minus (h : Works c u) (l : Works c v) : Works c fun i => u i - v i := by
  refine iterate (fun i j => u i - j) l h h.bound (fun _ _ _ => by simp) ?_
  intro d _ _ ha
  exact ha.pred.eq fun _ => Nat.sub_sub _ _ _

theorem mul (h : Works c u) (l : Works c v) : Works c fun i => u i * v i := by
  refine iterate (fun i j => u i * j) l (by simp only [mul_zero]; exact const 0)
    (h.bound.mul l.bound) (fun _ _ hj => by rw [wt_nat]; exact Nat.mul_le_mul_left _ hj) ?_
  intro d hd _ ha
  exact (ha.add (h.along Sigma.fst hd)).eq fun _ => (Nat.mul_succ ..).symm

theorem pow (h : Works c u) (n : ℕ) : Works c fun i => (u i)^n := by
  induction n with
  | zero => simpa using (const (c := c) 1)
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem eval (h : Works c u) (p : Cost) : Works c fun i => p.eval (u i) := by
  induction p using Polynomial.induction_on' with
  | add _ _ ha hb => simp only [Polynomial.eval_add]; exact ha.add hb
  | monomial n k => simp only [Polynomial.eval_monomial]; exact (const k).mul (h.pow n)

theorem neg (h : Works c b) : Works c fun i => !(b i) :=
  (h.cond (const false) (const true)).eq fun i => by simp

theorem ofTrue {P : ι → Prop} (h : Works c b) (hh : ∀ i, P i ↔ b i = true) : Tests c P :=
  h.eq fun i => by simp [hh]

theorem truth (h : Works c b) : Tests c (fun i => b i = true) := h.ofTrue fun _ => Iff.rfl

theorem isZero (h : Works c u) : Tests c fun i => u i = 0 :=
  ofTrue (b := fun i => (unary (u i)).head?.isNone)
    (h.fast.observe Option.isNone) fun i => by cases u i <;> simp [unary_succ]

theorem le (h : Works c u) (k : Works c v) : Tests c fun i => u i ≤ v i := by
  simpa only [← Nat.sub_eq_zero_iff_le] using (h.minus k).isZero

theorem lt (h : Works c u) (k : Works c v) : Tests c fun i => u i < v i := h.succ.le k

end Works

namespace Tests
variable {P Q : ι → Prop}

theorem dec (h : Tests c P) [∀ i, Decidable (P i)] : Works c (fun i => decide (P i)) := by
  unfold Tests at h
  exact h.eq fun i => by simp

theorem iff (h : Tests c P) (e : ∀ i, P i ↔ Q i) : Tests c Q :=
  (show P = Q from funext fun i => propext (e i)) ▸ h

theorem sub (h : Tests c P) (r : κ → ι) : Tests (fun k => c (r k)) (fun k => P (r k)) :=
  h.dec.sub r

theorem along (h : Tests c P) (r : κ → ι) {d : κ → Bits} (hc : Fast d (fun k => c (r k))) :
    Tests d (fun k => P (r k)) := h.dec.along r hc

theorem const (p : Prop) : Tests c (fun _ => p) := Works.const _

theorem branch (h : Tests c P)
    (ha : Works (fun k : {i // P i} => c k) (fun k => f k))
    (hb : Works (fun k : {i // ¬ P i} => c k) (fun k => f k)) : Works c f :=
  h.dec.branch (ha.sub fun k : {i // decide (P i) = true} => ⟨k.val,of_decide_eq_true k.2⟩)
    (hb.sub fun k : {i // decide (P i) = false} => ⟨k.val,of_decide_eq_false k.2⟩)

theorem split (h : Tests c P)
    (ha : Tests (fun k : {i // P i} => c k) (fun k => Q k))
    (hb : Tests (fun k : {i // ¬ P i} => c k) (fun k => Q k)) : Tests c Q :=
  h.branch ha.dec hb.dec

theorem ite (h : Tests c P) [∀ i, Decidable (P i)] (l : Works c f) (r : Works c g) :
    Works c (fun i => if P i then f i else g i) :=
  (h.dec.cond l r).eq fun i => by simp

theorem not (h : Tests c P) : Tests c fun i => ¬P i := h.dec.neg.ofTrue fun i => by simp
theorem and (h : Tests c P) (l : Tests c Q) : Tests c fun i => P i ∧ Q i :=
  (h.ite l.dec (Works.const false)).ofTrue fun i => by by_cases hp : P i <;> simp [hp]
theorem or (h : Tests c P) (l : Tests c Q) : Tests c fun i => P i ∨ Q i :=
  (h.ite (Works.const true) l.dec).ofTrue fun i => by by_cases hp : P i <;> simp [hp]
theorem imp (h : Tests c P) (l : Tests c Q) : Tests c fun i => P i → Q i :=
  (h.not.or l).iff fun _ => imp_iff_not_or.symm
theorem equiv (h : Tests c P) (l : Tests c Q) : Tests c fun i => P i ↔ Q i :=
  ((h.imp l).and (l.imp h)).iff fun _ => iff_iff_implies_and_implies.symm

end Tests

theorem Works.same (h : Works c u) (l : Works c v) : Tests c fun i => u i = v i :=
  ((h.le l).and (l.le h)).iff fun _ => le_antisymm_iff.symm
theorem Works.sameBit {a : ι → Bool} (h : Works c a) (l : Works c b) :
    Tests c fun i => a i = b i := (h.truth.equiv l.truth).iff fun _ => Bool.eq_iff_iff.symm

end OpenLoop.Timed
end
