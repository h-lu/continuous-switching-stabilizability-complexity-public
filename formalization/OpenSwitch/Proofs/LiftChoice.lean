module

public import OpenSwitch.Proofs.LiftModes
public import OpenSwitch.Proofs.VariableRow
/-! Lifting a negative coefficient, including any prescribed minimum dwell. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Lift

variable {L : Table m d} {v f : QVec d} {a : ℕ} {η : ℚ} {c : Timing}

theorem reset_effective {F : ℕ → QVec d} (L : Table m d) (a : ℕ) (η : ℚ) (v : QVec d)
    (h : EffectiveVector F) : EffectiveTable (fun e => liftTable L a η v (F e)) := by
  have hv (i : Fin (d+1)) : Computable (fun e => liftedVector η (F e) i) := by
    cases i using Fin.cases with
    | zero => simpa [liftedVector] using (Computable.const (α := ℕ) (1:ℚ))
    | succ j =>
      simpa [liftedVector] using Primrec.rat_mul.to_comp.comp (Computable.const η)
        (EffectiveVector.iff.mp h j)
  have h1 (i j : Fin (d+1)) :
      Computable fun e => (outer (liftedVector η v) (liftedVector η (F e)) - 1) i j := by
    exact Primrec.rat_sub.to_comp.comp
      (Primrec.rat_mul.to_comp.comp (Computable.const _) (hv j)) (Computable.const _)
  exact effective_append (T := fun _ => modes L a) (C := fun e => reset η v (F e))
    (Computable.const _) (comp_matmul (comp_matmul (fun _ _ => Computable.const _) h1)
      (fun _ _ => Computable.const _))

theorem positive_case (hm : 0 < m) (hL : Commuting (realize L)) (hf : pairQ f v = 0)
    (hη : 0 < η) (hl : PositiveLift L a η v f)
    (hc : ValidClock c) {w : Word d}
    (hw : Legal (realize L) .listed .free w) (ht : Duration c (elapsed w))
    (hg : gain (asReal f) (endpoint w) (asReal v) < 0) :
    TwoHolds (realize (modes L a)) (realMat (reset η v f)) c := by
  let D := extModes (realize L) a
  let u := asReal (liftedVector η v)
  let g := asReal (liftedVector η f)
  let R := back 1 u g
  have hh : |gain g (endpoint (liftWord a w)) u| < 1 := by
    obtain ⟨hpos,he⟩ := hl.2.2.2 w hw
    rw [abs_of_pos hpos,he]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) hg)
  obtain ⟨p,hp,he⟩ := (ext_commuting hL a).one_hold hm (legal_lift hw a)
    (by rw [elapsed_lift]; exact ht.1)
  rw [elapsed_lift] at he
  have ha : Allowed D .hull (mix D p) := ⟨p,hp,rfl⟩
  have hw' : Legal (appendMode D R) .hull c [(elapsed w,mix D p)] :=
    legal_cons.mpr ⟨⟨ht,ha.append _⟩,legal_nil⟩
  obtain ⟨T₀,hT⟩ := long_return (normalized hf η) zero_lt_one hw' (Allowed.last _ _ _)
    (by rw [endpoint_cons,endpoint_nil,one_mul,← he]; exact hh)
  obtain ⟨t,ht',hd⟩ := Duration.exists_gt hc T₀
  have hgood := (pair d).good (lift_eq L a η v f) (hT t ht'.le hd)
  refine ⟨p,elapsed w,t,hp,?_⟩
  rw [← realize_append,mix_conjugate (modes_eq L a),reset_eq]
  exact hgood

theorem negative_case (hf : pairQ f v = 0)
    (hb : ∀ w, Legal (realize L) .listed .free w → 0 ≤ gain (asReal f) (endpoint w) (asReal v)) :
    ¬ Stable (realize (liftTable L a η v f)) .hull .free := by
  rw [(pair d).stable_iff (Nat.succ_pos _) (c := .free) trivial (lift_eq L a η v f)]
  apply return_obstructs (normalized hf η) zero_lt_one
  intro w hw
  obtain ⟨z,hz,rfl⟩ := unlift hw
  rw [gain_lift hz]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hb z hz))

end Lift
end OpenLoop
end
