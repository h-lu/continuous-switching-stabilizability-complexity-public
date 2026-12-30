module

public import OpenSwitch.Proofs.LiftChoice
public import OpenSwitch.Proofs.LowCriterion
public import OpenSwitch.Proofs.ProjectionMean

/-!
Transfer the sign test to periods for every clock and exclude static stability after lifting.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Hold
open Lift

variable {Q : Table m d} {v g : QVec d} {a : ℕ} {η : ℚ}
  {w : Word d} {c : Timing} {L : Family m d}

theorem damped (L : Family m d) : damp L = translate (-1) L := by
  funext i; simp [damp,translate,sub_eq_add_neg]

theorem gain_nonneg (hi : ∀ i, Q i * Q i = Q i)
    (hn : ∀ l, 0 ≤ PolyCircuit.evalQ Q v g l) (hw : Legal (realize Q) .listed .free w) :
    0 ≤ gain (asReal g) (endpoint w) (asReal v) := by
  have hh := hw.shiftWord (-1)
  rw [← damped] at hh
  have ht := gain_lower hi hn hh
  rw [Rat.cast_zero,endpoint_shiftWord,gain_smul] at ht
  exact nonneg_of_mul_nonneg_right ht (Real.exp_pos _)

theorem gain_negative (hi : ∀ i, Q i * Q i = Q i) {l : List (Fin m)}
    (hg : PolyCircuit.evalQ Q v g l < 0) (hc : ValidClock c) :
    ∃ w, Legal (realize Q) .listed c w ∧ gain (asReal g) (endpoint w) (asReal v) < 0 := by
  have hl := ((continuous_gain (asReal g) (asReal v)).tendsto _).comp (repeated_limit hi l)
  rw [← PolyCircuit.cast_eval] at hl
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds
    (show (PolyCircuit.evalQ Q v g l:ℝ) < 0 by exact_mod_cast hg)))
  obtain ⟨t,ht,hd⟩ := Duration.exists_gt hc T
  let w := repeatHolds (realize Q) l t
  have hw := (repeat_legal (realize Q) l hd).shiftWord 1
  have he : translate 1 (damp (realize Q)) = realize Q := by funext i; simp [translate,damp]
  rw [he] at hw
  refine ⟨_,hw,?_⟩
  rw [endpoint_shiftWord,gain_smul]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hT t ht.le)

theorem six_period (h : pairQ g v = 0) (he : 0 < η) (hl : PositiveLift Q a η v g)
    (hc : ValidClock c) (hw : Legal (realize Q) .listed c w)
    (hg : gain (asReal g) (endpoint w) (asReal v) < 0) :
    ∃ w, GoodPeriod (realize (liftTable Q a η v g)) .listed c w := by
  obtain ⟨hp,hr⟩ := hl.2.2.2 w hw.free
  have hh := (abs_of_pos hp).trans_lt (hr.trans_lt
    (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) hg)))
  obtain ⟨word,hword⟩ := close_return (normalized h η) hc (legal_lift hw a) hh
  exact ⟨_,(pair d).good (lift_eq Q a η v g) hword⟩

theorem six_times {e : ℕ} (hi : ∀ i, Q i * Q i = Q i)
    (h : pairQ g v = 0) (he : 0 < η) (hl : PositiveLift Q a η v g)
    (hy : Halt e → ∃ l, PolyCircuit.evalQ Q v g l < 0)
    (hn : ¬ Halt e → ∀ l, 0 ≤ PolyCircuit.evalQ Q v g l) :
    TimesCorrect (realize (liftTable Q a η v g)) e := by
  apply criterion (Nat.succ_pos _)
  · refine ⟨Fin.last m,?_⟩
    rw [lift_eq,(pair d).abscissa_eq,append_last]
    exact back_critical (normalized h η)
  · intro c hc hh
    obtain ⟨_,hg⟩ := hy hh
    obtain ⟨w,hw,hg⟩ := gain_negative hi hg hc
    exact six_period h he hl hc hw hg
  exact fun hh => negative_case h fun _ => gain_nonneg hi (hn hh)

theorem mix_aux {p : Vec m} (hp : Simplex p) (a : ℕ) (L : Family m d) :
    mix (extModes L a) p = auxiliary (a:ℝ) (mix L p) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [mix,extModes,Matrix.sum_apply,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.2]

theorem aux_gain (P : Mat d) (a : ℕ) (η : ℚ) (g v : QVec d) {t : ℝ} (ht : 0 ≤ t) :
    gain (asReal (liftedVector η g)) (flow (auxiliary (a:ℝ) P) t) (asReal (liftedVector η v)) =
    1 + (η:ℝ)^2 * Real.exp (-(a:ℝ)*t) * gain (asReal g) (flow P t) (asReal v) := by
  rw [gain_dot,gain_dot,real_lift,real_lift,flow_action _ _ _ _ ht,Matrix.mulVec_smul]
  rw [dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_zero,one_mul]
  simp only [Fin.cons_succ]
  change 1 + ((η:ℝ) • asReal g) ⬝ᵥ (_ • ((η:ℝ) • _)) = _
  rw [smul_dotProduct,dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

theorem six_nonstatic (hm : 0 < m) (h : pairQ g v = 0)
    (hp : ∀ p, Simplex p → ∀ k : ℕ,
      0 ≤ gain (asReal g) (mix (realize Q) p ^ k) (asReal v)) :
    ¬ Static (realize (liftTable Q a η v g)) := by
  let D := extModes (realize Q) a
  let R := back 1 (asReal (liftedVector η v)) (asReal (liftedVector η g))
  have hh : ¬ Static (appendMode D R) := by
    apply no_static hm (normalized h η)
    intro p hq t ht
    rw [mix_aux hq,aux_gain _ _ _ _ _ ht]
    have he := exp_gain (hp p hq) ht
    rw [mul_zero] at he
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) he)
  rintro ⟨_,⟨p,hp,rfl⟩,hu⟩
  rw [mix_conjugate (lift_eq Q a η v g),Hurwitz,(pair d).spectrum_eq] at hu
  exact hh ⟨_,⟨p,hp,rfl⟩,hu⟩

end Hold

end OpenLoop
end
