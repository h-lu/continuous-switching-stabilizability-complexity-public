module

public import OpenSwitch.Proofs.QuadraticSample
public import OpenSwitch.Proofs.TableTime

/-!
Decide the sign of a rational linear combination of one and a square root using rational
comparisons.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Plane

def signRule (a b D : ℚ) : Prop :=
  (a ≤ 0 ∧ (b ≤ 0 ∨ b^2*D ≤ a^2)) ∨ (b ≤ 0 ∧ a^2 ≤ b^2*D)

theorem sign_geom (a b : ℝ) :
    a + b ≤ 0 ↔ (a ≤ 0 ∧ (b ≤ 0 ∨ b^2 ≤ a^2)) ∨ (b ≤ 0 ∧ a^2 ≤ b^2) := by
  constructor
  · intro h
    rcases le_total 0 a with ha|ha
    · right
      have hn : b ≤ 0 := by linarith
      exact ⟨hn,by rw [← neg_sq b,sq_le_sq₀ ha (neg_nonneg.mpr hn)]; linarith⟩
    · left
      refine ⟨ha,or_iff_not_imp_left.mpr fun hb => ?_⟩
      rw [← neg_sq a,sq_le_sq₀ (by linarith) (neg_nonneg.mpr ha)]
      linarith
  · rintro (⟨ha,hb|hb⟩|⟨hb,ha⟩)
    · linarith
    · apply le_trans (add_le_add_right (le_abs_self b) a)
      rw [← neg_sq a,← sq_abs b, sq_le_sq₀ (abs_nonneg _) (neg_nonneg.mpr ha)] at hb
      linarith
    · apply le_trans (add_le_add_left (le_abs_self a) b)
      rw [← neg_sq b,← sq_abs a, sq_le_sq₀ (abs_nonneg _) (neg_nonneg.mpr hb)] at ha
      linarith

theorem sign_rule (a b D : ℚ) (hd : 0 ≤ D) :
    (a : ℝ) + b * Real.sqrt D ≤ 0 ↔ signRule a b D := by
  have hp : (0:ℝ) ≤ D := by exact_mod_cast hd
  by_cases h : D = 0
  · simp [signRule,h,sq_nonneg]
    intro _ h; nlinarith [sq_nonneg a]
  have hl : 0 < Real.sqrt D := Real.sqrt_pos.mpr (lt_of_le_of_ne hp (by exact_mod_cast Ne.symm h))
  have hb : (b:ℝ)*Real.sqrt D ≤ 0 ↔ (b:ℝ) ≤ 0 := by
    constructor
    · exact fun h => le_of_not_gt fun hn => h.not_gt (mul_pos hn hl)
    · exact fun h => mul_nonpos_of_nonpos_of_nonneg h hl.le
  rw [sign_geom,hb,mul_pow,Real.sq_sqrt hp]
  unfold signRule
  norm_cast

def constTerm (p : Curve) (t u D : ℚ) :=
  p.1*(t^2 + u^2*D) + p.2.1*t + p.2.2
def rootTerm (p : Curve) (t u : ℚ) := 2*p.1*t*u+p.2.1*u

theorem atX_rule (p : Curve) (t u D : ℚ) (hd : 0 ≤ D) :
    atX p (t + u * Real.sqrt D) ≤ 0 ↔ signRule (constTerm p t u D) (rootTerm p t u) D := by
  rw [← sign_rule _ _ _ hd]
  apply iff_of_eq
  congr 1
  unfold atX constTerm rootTerm
  push_cast
  linear_combination (p.1:ℝ)*u^2 * (Real.sq_sqrt (show (0:ℝ) ≤ D by exact_mod_cast hd))

end Plane

namespace Timed
open Plane

variable {ι κ α : Type} [Glyph α] {c : ι → Bits} {m : ι → ℕ}
  {F : ∀ i, Fin (m i) → α} {a b D : ι → ℚ} {q : ι → Curve}

def Grid (c : ι → Bits) {m : ι → ℕ} (F : ∀ i, Fin (m i) → α) :=
  Works c fun i => List.ofFn (F i)
theorem Grid.list (h : Grid c F) : Works c fun i => List.ofFn (F i) := h
theorem Grid.len (h : Grid c F) : Works c m := h.list.length.eq fun _ => List.length_ofFn
theorem Grid.along (h : Grid c F) (r : κ → ι) {d : κ → Bits} (hc : Fast d (fun k => c (r k))) :
    Grid d (m := fun k => m (r k)) (fun k => F (r k)) := h.list.along r hc
theorem Grid.get (h : Grid c F) {j : ∀ i, Fin (m i)} (hj : Works c fun i => (j i).val) :
    Works c fun i => F i (j i) := (h.list.get hj (fun i => by simp)).eq fun _ => by simp
theorem Grid.stage (h : Grid c F) {d : Stage m → Bits} (hd : Fast d (fun z => c z.1))
    (hj : Works d fun z => z.2.val) : Works d fun z => F z.1 z.2 :=
  (h.along Sigma.fst hd).get (j := Sigma.snd) hj

theorem Tests.signRule (ha : Works c a) (hb : Works c b) (hd : Works c D) :
    Tests c fun i => Plane.signRule (a i) (b i) (D i) :=
  ((ha.qle (Works.const 0)).and ((hb.qle (Works.const 0)).or
    (((hb.qpow 2).qmul hd).qle (ha.qpow 2)))).or
    ((hb.qle (Works.const 0)).and ((ha.qpow 2).qle ((hb.qpow 2).qmul hd)))

theorem Works.discrim (h : Works c q) : Works c fun i => discriminant (q i) :=
  (h.snd.fst.qpow 2).qsub (((Works.const 4).qmul h.fst).qmul h.snd.snd)
theorem Works.center (h : Works c q) : Works c fun i => Plane.center (q i) :=
  h.snd.fst.qneg.qdiv ((Works.const 2).qmul h.fst)
theorem Works.factor (h : Works c q) : Works c fun i => factorX (q i) :=
  (Works.const 1).qdiv ((Works.const 2).qmul h.fst)
theorem Works.affine (h : Works c q) : Works c fun i => affineZero (q i) :=
  h.snd.snd.qneg.qdiv h.snd.fst

theorem Tests.atRadical (h : Works c q) (ht : Works c a) (hu : Works c b) (hd : Works c D) :
    Tests c fun i => atX (q i) (a i + b i * Real.sqrt (D i)) ≤ 0 := by
  let E := fun i => max 0 (D i)
  have he : Works c E := (((Works.const 0).qle hd).ite hd (Works.const 0)).eq fun _ => by
    simp only [E,max_def]
  have hv := (h.fst.qmul ((ht.qpow 2).qadd ((hu.qpow 2).qmul he))).qadd (h.snd.fst.qmul ht)
  have hl := ((((Works.const 2).qmul h.fst).qmul ht).qmul hu).qadd (h.snd.fst.qmul hu)
  refine (Tests.signRule (hv.qadd h.snd.snd) hl he).iff fun i => ?_
  have hx : Real.sqrt (E i) = Real.sqrt (D i) := by
    simp only [E,Rat.cast_max,Rat.cast_zero]
    rcases le_total 0 (D i : ℝ) with ha|ha
    · rw [max_eq_right ha]
    · rw [max_eq_left ha,Real.sqrt_zero,Real.sqrt_eq_zero_of_nonpos ha]
  rw [← hx]
  exact (atX_rule _ _ _ _ (le_max_left ..)).symm

end Timed

end OpenLoop
end
