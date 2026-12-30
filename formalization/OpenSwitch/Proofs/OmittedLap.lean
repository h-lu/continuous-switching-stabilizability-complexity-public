module

public import OpenSwitch.Proofs.ZeroBridge

/-!
Analyze a lap seen from the predecessor and the readout after a partial traversal.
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

variable {ε : ℚ} {w : List (Fin h)}

theorem lap_jump (hs : FixedSlots P) (hw : Lap P w) :
    ¬ Forward (circuit P ε) P.pre w := by
  obtain ⟨hm,hl⟩ := (lap_iff hs).mp hw
  have hn := hs.1
  intro hf
  cases w with
  | nil => simp at hl; omega
  | cons s w =>
    have hx := (march_step.mp hm).1
    have h₁ := next_cases hx
    have h₂ : (base P).val = 0 := hs.2.2.1
    have h₃ := hs.2.2.2.1
    obtain ⟨hy,_⟩ := walk_step.mp (forward_iff.mp hf)
    rcases hy with hy|hy
    · have := congrArg Fin.val hy; omega
    · have := next_cases hy; omega

theorem first_pos {x : QVec 3} (hx : 4 ≤ leastValue (asReal x)) : 0 < x 0+x 1 := by
  have h := (show (0:ℝ) < 4 by norm_num).trans_le (hx.trans (least_first _))
  exact_mod_cast (show (0:ℝ) < (x 0:ℝ)+(x 1:ℝ) from h)

theorem omitted_lap (ha : FixedData A P) (he : 0 < ε)
    (hc : Polygon A (circuit P ε) 1) :
    let C := circuit P ε
    ∃ w : List (Fin h), output C (rootColumn C) w = (P.G:ℚ)^4 • storedStart ∧
      0 < output C (priorColumn C) w 0 + output C (priorColumn C) w 1 := by
  obtain ⟨w,hw,_,ht⟩ := run_lap ha (List.nil_sublist _)
  have hs := ha.2.2.2.1
  have hm := ((lap_iff hs).mp hw).1
  have hx := hw.end_eq hs
  refine ⟨w,?_,first_pos ((hc.2.2.2.2.2.2 w).1 (lap_jump hs hw))⟩
  apply as_inj
  dsimp only [output,rootColumn]
  rw [read_stored,show (circuit P ε).vertex (circuit P ε).root=base P from rfl,
    value_append,hx,value,value,crossRead,one_mul,
    show (circuit P ε).V P.root * (circuit P ε).U (base P) = 1 from stay ha ε _,one_mul,
    hm.walk.value_eq ha he,hm.route_eq hs.1,ht,disc_nil,actQ_one,real_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec]

theorem prefix_output {C : Circuit n h} (w l : List (Fin h)) (y : QVec 5) :
    output C y (w++C.root::l) =
      (exitMap C * discrete (projections C) l * entrance C).mulVec (output C y w) := by
  simp only [output,disc_append,disc_cons,exitMap,entrance,projections,
    Matrix.mulVec_mulVec,Matrix.mul_assoc]

end PolyCircuit
end OpenLoop
end
