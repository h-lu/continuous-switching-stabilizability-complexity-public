module

public import OpenSwitch.Proofs.RadicalTest

/-!
Test both orientations of projective motion through a finite collection of quadratic sign
conditions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Plane

def turns (L : Table m 2) (s : ℚ) :=
  ∀ x : Vec 2, x ≠ 0 → ∃ i, 0 < s * angular (realMat (L i)) x

def angleCurve (s : ℚ) (A : RatMat 2) : Curve :=
  (-s*A 0 1,s*(A 1 1-A 0 0),s*A 1 0)

theorem angle_formula (s : ℚ) (A : RatMat 2) (x : Vec 2) :
    (s:ℝ)*angular (realMat A) x =
      (angleCurve s A).1 * (x 1)^2 + (angleCurve s A).2.1*x 0*x 1 + (angleCurve s A).2.2*(x 0)^2 := by
  simp [angular,Matrix.mulVec,dotProduct,Fin.sum_univ_two,realMat,angleCurve]
  ring

theorem turns_iff (L : Table m 2) (s : ℚ) :
    turns L s ↔ (∃ i, 0 < (angleCurve s (L i)).1) ∧
      ¬ ∃ t, Feasible (fun i => angleCurve s (L i)) t := by
  constructor
  · intro h
    constructor
    · obtain ⟨i,hi⟩ := h ![0,1] (by intro h; simpa using congrFun h 1)
      rw [angle_formula] at hi
      exact ⟨i,by simpa using hi⟩
    · rintro ⟨t,ht⟩
      obtain ⟨i,hi⟩ := h ![1,t] (by intro h; simpa using congrFun h 0)
      apply (ht i).not_gt
      rw [angle_formula] at hi
      simpa [atX] using hi
  · rintro ⟨⟨i,hi⟩,h⟩ x hx
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := by
        intro h1; apply hx; funext j; fin_cases j <;> assumption
      refine ⟨i,?_⟩
      rw [angle_formula,h0]
      simp only [mul_zero,zero_mul,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      exact mul_pos (by exact_mod_cast hi) (sq_pos_of_ne_zero h1)
    have hq : ¬∀ j, atX (angleCurve s (L j)) (x 1/x 0) ≤ 0 := fun hv => h ⟨_,hv⟩
    push Not at hq
    obtain ⟨j,hj⟩ := hq
    refine ⟨j,?_⟩
    rw [angle_formula]
    convert mul_pos hj (sq_pos_of_ne_zero h0) using 1
    unfold atX
    field_simp

theorem canTurn_iff (L : Table m 2) :
    CanTurn (realize L) ↔ turns L (-1) ∨ turns L 1 := by
  constructor
  · rintro ⟨s,rfl|rfl,h⟩
    · left; simpa [turns,realize] using h
    · right; simpa [turns,realize] using h
  · rintro (h|h)
    · exact ⟨-1,Or.inl rfl,by simpa [turns,realize] using h⟩
    · exact ⟨1,Or.inr rfl,by simpa [turns,realize] using h⟩

end Plane

namespace Timed
open Plane
variable {ι κ : Type} {c : ι → Bits} {m : ι → ℕ} {F : ∀ i, Fin (m i) → Curve}
  {a b D : ι → ℚ} {L : ∀ i, Table (m i) 2}

theorem Grid.atRoot (h : Grid c F) (ha : Works c a) (hb : Works c b) (hd : Works c D) :
    Tests c fun i => Feasible (F i) ((a i : ℝ)+ b i * Real.sqrt (D i)) := by
  refine Tests.allFin (P := fun i j => atX (F i j) ((a i : ℝ)+ b i * Real.sqrt (D i)) ≤ 0)
    h.len ?_
  intro e he hj
  exact Tests.atRadical (h.stage he hj) (ha.along Sigma.fst he)
    (hb.along Sigma.fst he) (hd.along Sigma.fst he)

theorem Grid.atRat (h : Grid c F) (ha : Works c a) :
    Tests c fun i => Feasible (F i) (a i) :=
  (h.atRoot ha (Works.const 0) (Works.const 0)).iff fun _ => by simp

theorem Grid.feasible (h : Grid c F) : Tests c fun i => ∃ t, Feasible (F i) t := by
  simp_rw [sample]
  refine Tests.or ((h.atRat (Works.const 0)).iff fun _ => by simp) (Tests.anyFin h.len ?_)
  intro e he hj
  have hq := h.stage he hj
  have hg := h.along Sigma.fst he
  exact (hg.atRat hq.affine).or (((Works.const 0).qle hq.discrim).and
    ((hg.atRoot hq.center hq.factor hq.discrim).or (hg.atRoot hq.center hq.factor.qneg hq.discrim)))

abbrev PlaneTime (c : ι → Bits) {m : ι → ℕ} (L : ∀ i, Table (m i) 2) :=
  TableTime c (m := m) (d := fun _ => 2) L

theorem TableTime.coord (h : PlaneTime (m := m) c L) {j : ∀ i, Fin (m i)}
    (hj : Works c fun i => (j i).val) (k l : Fin 2) :
    Works c fun i => L i (j i) k l :=
  h.cell (a := j) (b := fun _ => k) (e := fun _ => l) hj (Works.const _) (Works.const _)

theorem TableTime.turns (h : PlaneTime (m := m) c L) (s : ℚ) :
    Tests c fun i => Plane.turns (L i) s := by
  have hg : Grid c (m := m) (fun i j => angleCurve s (L i j)) := by
    refine h.modes.ofFn (w := fun i j => angleCurve s (L i j)) ?_
    intro e he hj
    have hl := (h.along Sigma.fst he).coord (j := Sigma.snd) hj
    exact ((Works.const (-s)).qmul (hl 0 1)).pair
      (((Works.const s).qmul ((hl 1 1).qsub (hl 0 0))).pair ((Works.const s).qmul (hl 1 0)))
  simp_rw [turns_iff]
  exact (Tests.anyFin h.modes (fun _ he hj => (Works.const 0).qlt (hg.stage he hj).fst)).and
    hg.feasible.not

theorem TableTime.canTurn (h : PlaneTime (m := m) c L) :
    Tests c fun i => CanTurn (realize (L i)) :=
  ((h.turns (-1)).or (h.turns 1)).iff fun _ => (canTurn_iff _).symm
end Timed

end OpenLoop
end
