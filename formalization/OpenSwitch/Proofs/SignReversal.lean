module

public import OpenSwitch.Proofs.ReadSigns

/-!
Bound reversed and forward words together to deduce the inequality for powers of a mean.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace PolyCircuit
variable {D E : ℚ} {M N : RatMat 2} {X Y : Vec 3}

variable {h : ℕ} {P : Preset m n h} {A : Table m 2} {i j k : Fin n} {s : Fin h}

namespace SignData

variable {R H L δ : ℚ} {e N : ℕ} {w : List (Fin h)}
    (g : SignData D R A P N H L δ e)
include g

theorem bad_nonneg (hw : ¬ Forward (signBuild P L) (base P) w) :
    let C := signBuild P L
    0 ≤ (evalQ (projections C) (rootColumn C) (signs C δ false) w:ℝ) := by
  have ht := g.bad_root hw
  have hh : 4 ≤ leastValue (asReal (output (signBuild P L) (rootColumn (signBuild P L)) w)) :=
    (g.poly.2.2.2.2.2.1 w).1 hw
  exact le_trans (by linarith) ht

theorem good_lower (hw : Forward (signBuild P L) (base P) w) :
    let C := signBuild P L
    (0:ℝ) - ((H:ℝ)^moves C (base P) w * asReal storedStart 0) ≤
      (evalQ (projections C) (rootColumn C) (signs C δ false) w:ℝ) := by
  have hf := forward_iff.mp hw
  dsimp only
  rw [zero_sub,sign_zero_eq,eval_out,pair_real,output,rootColumn,read_stored,move_count,
    show (signBuild P L).vertex (signBuild P L).root = base P from rfl,
    hf.value_eq g.fixed (fitted_pos _ _)]
  exact (neg_le_neg (g.cap.upper_word g.fixed _ lor_stored)).trans
    (sign_crude g.pos g.half (tiny_word g.fixed _ _ lor_stored).1)

theorem stopped (hw : Forward (signBuild P L) (base P) w)
    (hm : moves (signBuild P L) (base P) w=0) :
    let C := signBuild P L
    evalQ (projections C) (rootColumn C) (signs C δ false) w=0 := by
  dsimp only
  have hf := forward_iff.mp hw
  rw [move_count,List.length_eq_zero_iff] at hm
  rw [sign_zero_eq,eval_out,output,rootColumn,Matrix.mulVec_mulVec,close_value,
    show (signBuild P L).vertex (signBuild P L).root = base P from rfl,
    hf.value_eq g.fixed (fitted_pos _ _),hm,disc_nil,Matrix.one_mulVec,← ray_start,signed_ray]
  simp [startLine]

theorem opposite (hw : ¬ Forward (signBuild P L) (base P) w)
    (hf : Forward (signBuild P L) (base P) w.reverse)
    (hm : 0 < moves (signBuild P L) (base P) w) :
    let C := signBuild P L
    (H:ℝ)^moves C (base P) w * asReal storedStart 0 ≤
      (evalQ (projections C) (rootColumn C) (signs C δ false) w:ℝ) := by
  have hb : Large P (fitted P L) (16*(H:ℝ)) :=
    (large_fit P g.fixed _).mono (g.large.trans (price_spec g.fixed L).1)
  have hp := g.cap.one
  have hh := g.bad_root hw
  dsimp only at hh ⊢
  apply le_trans _ hh
  rw [rootColumn,output,read_stored,move_count]
  rw [move_count] at hm
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (reverse_rate g.fixed (by linarith) hb
    (backwards hf) lor_stored hm)
  rw [mul_pow,mul_comm _ (2:ℝ),← mul_assoc,
    show (signBuild P L).vertex (signBuild P L).root = base P from rfl]
  have ht := lor_time lor_stored
  have hp' := zero_le_one.trans hp
  gcongr
  exact (by norm_num : (2:ℝ) ≤ 16).trans (le_self_pow₀ (by norm_num) hm.ne')

theorem forward_pair (hw : Forward (signBuild P L) (base P) w) :
    let C := signBuild P L
    let f := evalQ (projections C) (rootColumn C) (signs C δ false)
    0 ≤ (f w:ℝ) + f w.reverse := by
  let C := signBuild P L
  by_cases hh : Forward C (base P) w.reverse
  · have he (v : List (Fin h)) (h₁ : Forward C (base P) v) (h₂ : Forward C (base P) v.reverse) :
        evalQ (projections C) (rootColumn C) (signs C δ false) v = 0 := by
      rw [sign_zero_eq,eval_out,still_output g.fixed (fitted_pos _ _) h₁ h₂,← ray_start,signed_ray]
      simp [startLine]
    dsimp only
    rw [he w hw hh,he _ hh (by simpa)]; simp
  have hm : moves C (base P) w.reverse = moves C (base P) w := same_moves C w
  by_cases hz : moves C (base P) w = 0
  · dsimp only
    rw [g.stopped hw hz,Rat.cast_zero,zero_add]
    exact g.bad_nonneg hh
  have ht := g.opposite hh (by simpa) (by rw [hm];omega)
  dsimp only at ht ⊢
  rw [hm] at ht
  have hl := g.good_lower hw
  dsimp only at hl
  linarith only [ht,hl]

theorem power : PowerBound (signBuild P L) (signs (signBuild P L) δ false) 0 := by
  apply paired_mean
  intro w
  rw [mul_zero]
  by_cases hw : Forward (signBuild P L) (base P) w
  · exact g.forward_pair hw
  by_cases hr : Forward (signBuild P L) (base P) w.reverse
  · rw [add_comm]; simpa using g.forward_pair hr
  exact add_nonneg (g.bad_nonneg hw) (g.bad_nonneg hr)

end SignData

end PolyCircuit
end OpenLoop
end
