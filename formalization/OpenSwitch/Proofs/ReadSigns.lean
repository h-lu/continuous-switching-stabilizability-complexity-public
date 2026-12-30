module

public import OpenSwitch.Proofs.SignWords
public import OpenSwitch.Proofs.SignSize
public import OpenSwitch.Proofs.LastJump
public import OpenSwitch.Proofs.Propagation

/-!
Verify the required lower bounds on rejected paths from the root and from its predecessor.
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

abbrev signBuild (P : Preset m n h) (L : ℚ) := circuit P (fitted P L)

structure SignData (D R : ℚ) (A : Table m 2) (P : Preset m n h) (N : ℕ)
    (H L δ : ℚ) (e : ℕ) : Prop where
  fixed : FixedData A P
  repeated : Repeats P
  doubles : Doubles A P.G
  cap : Cap P H
  vertices : n ≤ N
  cost : ∀ s j, errorMass P s j ≤ L
  large : 16*(H:ℝ) ≤ L
  letters : LetterList D R A
  separates : Separated A δ e
  pos : 0 < δ
  half : δ ≤ 1/2
  small : 24*(δ:ℝ)*(distortion H N:ℝ) ≤ 1

namespace SignData

variable {R H L δ b : ℚ} {e N : ℕ} {w : List (Fin h)}
    (g : SignData D R A P N H L δ e)
include g

theorem poly : Polygon A (signBuild P L) 1 :=
  polygon g.fixed g.doubles zero_lt_one (by linarith [g.large,g.cap.one])

theorem signed_bad (hb : 0 ≤ b) (hw : ¬ Walk P j w) (ht : stop P j w = base P)
    (hx : Lorentz X) :
    let Y := (realMat (value P (fitted P L) j w)).mulVec X
    leastValue Y/2 ≤ testSign δ b Y := by
  obtain ⟨a,p,Y,ha,hy,hk,h⟩ := last_jump g.fixed g.cap g.vertices g.cost hw ht hx
  have he := fitted_pos P L
  obtain ⟨_,hl,hq,_⟩ := price_spec g.fixed L
  have hv := ((all_bound g.fixed g.doubles he hl hq (large_fit P g.fixed _) j w).1 X hx).1
  apply first_lower hb g.pos g.small hv
  have h₀ : 0 ≤ (distortion H N:ℝ) := zero_le_one.trans
    (by exact_mod_cast distortion_one (by exact_mod_cast g.cap.one) N)
  rw [h]
  exact (ratio_product g.letters p hy h₀ hk).scale ha.le

theorem bad_root (hw : ¬ Forward (signBuild P L) (base P) w) :
    let C := signBuild P L
    let X := asReal (output C (rootColumn C) w)
    leastValue X/2 ≤ (evalQ (projections C) (rootColumn C) (signs C δ false) w:ℝ) := by
  dsimp only
  rw [sign_zero_eq,eval_out,pair_real,rootColumn,output,read_stored]
  exact g.signed_bad le_rfl (mt forward_iff.mpr hw) (close_end _ _ _) lor_stored

theorem reject_root (hh : ¬ Halt e) (w : List (Fin h)) :
    let C := signBuild P L
    0 ≤ evalQ (projections C) (rootColumn C) (signs C δ false) w := by
  let C := signBuild P L
  dsimp only
  by_cases hw : Forward C (base P) w
  · rw [sign_zero_eq,eval_out]
    exact rejected_word g.letters g.pos g.half le_rfl (by norm_num) g.separates hh
      g.poly.2.2.2.2.2.1 hw (.inl rfl)
  apply (Rat.cast_nonneg (K := ℝ)).mp
  exact le_trans (by
    have ht : 4 ≤ leastValue (asReal (output C (rootColumn C) w)) := (g.poly.2.2.2.2.2.1 w).1 hw
    linarith) (g.bad_root hw)

theorem reject_pre (hh : ¬ Halt e) (w : List (Fin h)) :
    let C := signBuild P L
    1 ≤ evalQ (projections C) (priorColumn C) (signs C δ true) w := by
  let C := signBuild P L
  have hp := g.poly.2.2.2.2.2.2
  have he := fitted_pos P L
  have hb := weight_pos g.pos
  have hu := weight_bound g.pos g.half
  dsimp only
  rw [sign_one_eq,eval_scaled,← div_eq_inv_mul,le_div_iff₀ hb,one_mul]
  by_cases hw : Forward C P.pre w
  · exact rejected_word g.letters g.pos g.half hb.le hu g.separates hh hp hw
      (.inr (prior_time g.fixed g.doubles he hw))
  have ht : 4 ≤ leastValue (asReal (output C (priorColumn C) w)) := (hp w).1 hw
  have hj : leastValue (asReal (output C (priorColumn C) w))/2 ≤
      testSign δ (weight δ) (asReal (output C (priorColumn C) w)) := by
    rw [output,prior_stored g.fixed he,read_stored]
    exact g.signed_bad hb.le (mt forward_iff.mpr hw) (close_end _ _ _) (start_pre g.fixed).1
  rw [← Rat.cast_le (K := ℝ),pair_real]
  have hu' : (weight δ:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hu
  exact le_trans (by linarith only [ht,hu']) hj

end SignData

end PolyCircuit
end OpenLoop
end
