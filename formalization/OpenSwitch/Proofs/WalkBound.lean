module

public import OpenSwitch.Proofs.LapActions

/-!
Bound partial walks and split paths containing an exceptional step for both prescribed starting
columns.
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

variable {w : List (Fin h)} {ε : ℚ}

def remaining (j : Fin n) := if j.val=0 then 0 else n-j.val

theorem remaining_next (hj : j.val ≠ 0) (he : NextVertex j i) :
    remaining j = remaining i + 1 := by
  have := next_cases he
  unfold remaining; split_ifs <;> omega

theorem head_bound (ha : FixedData A P) (hd : Doubles A P.G) (hw : March P j w) :
    Expands (realMat (discrete (operation P) w)) ((tiny P:ℝ)^(n+remaining j)) := by
  have hs := ha.2.2.2.1
  have hp := tiny_pos P
  induction w using WellFounded.induction (measure (List.length (α := Fin h))).wf generalizing j with
  | h w ih =>
    by_cases hl : w.length ≤ n
    · exact (tiny_word ha w).mono (pow_le_pow_of_le_one hp.le (tiny_one P)
        (hl.trans (Nat.le_add_right _ _)))
    by_cases hj : j.val=0
    · have he : j = base P := Fin.ext (hj.trans hs.2.2.1.symm)
      subst j
      obtain ⟨u,z,rfl,hu,hz,hlt⟩ := split_lap hs hw (by omega)
      rw [disc_append,realMat_mul]
      have hh := ih z hlt hz
      exact (hh.mul (lap_expands ha hd hu) (by positivity)).mono
        (le_mul_of_one_le_right (by positivity) (by norm_num))
    cases w with
    | nil => simp at hl
    | cons s w =>
      obtain ⟨he,ht⟩ := march_step.mp hw
      have hh := ih w (show w.length < (s::w).length by simp) ht
      rw [disc_cons,realMat_mul,remaining_next hj he,← add_assoc,pow_succ]
      exact hh.mul (tiny_step ha s) (by positivity)

def shrink (P : Preset m n h) : ℚ := (tiny P)^(2*n)

theorem shrink_pos (P : Preset m n h) : 0 < (shrink P:ℝ) := by
  rw [shrink,Rat.cast_pow]; exact pow_pos (tiny_pos P) _

theorem walk_bound (ha : FixedData A P) (hd : Doubles A P.G) (he : 0 < ε) (hw : Walk P j w) :
    Expands (realMat (value P ε j w)) (shrink P) := by
  rw [hw.value_eq ha he,shrink,Rat.cast_pow]
  exact (head_bound ha hd hw.march).mono (pow_le_pow_of_le_one (tiny_pos P).le (tiny_one P)
    (by unfold remaining; split <;> omega))

theorem split_bad (hw : ¬ Walk P j w) :
    ∃ u s z, w=u++s::z ∧ Walk P j u ∧ stop P j u ≠ P.vertex s ∧
      ¬ NextVertex (stop P j u) (P.vertex s) ∧ z.length < w.length := by
  induction w generalizing j with
  | nil => simp at hw
  | cons s w ih =>
    by_cases he : j=P.vertex s ∨ NextVertex j (P.vertex s)
    · obtain ⟨u,t,z,rfl,hu,hn,hh,hz⟩ := ih (j := P.vertex s)
        (fun h => hw (walk_step.mpr ⟨he,h⟩))
      exact ⟨s::u,_,_,rfl,walk_step.mpr ⟨he,hu⟩,hn,hh,by simp; omega⟩
    exact ⟨[],_,_,rfl,walk_nil _ _,not_or.mp he |>.1,not_or.mp he |>.2,by simp⟩

def startTime (P : Preset m n h) := 1/(2*P.E)

theorem energy (ha : FixedData A P) : 1 < P.E := by
  have : 1 < (P.G : ℚ) := by exact_mod_cast ha.1
  nlinarith [ha.2.1]

theorem start_pos (ha : FixedData A P) : 0 < (startTime P:ℝ) := by
  have ht := energy ha
  unfold startTime
  positivity

theorem start_base (ha : FixedData A P) : (startTime P:ℝ) ≤ asReal storedStart 0 := by
  have ht := energy ha
  change (startTime P:ℝ) ≤ ((1/2:ℚ):ℝ)
  rw [Rat.cast_le,startTime]
  field_simp
  linarith

def beforeStart (P : Preset m n h) := (axisBoost P.E ![1,0]).mulVec storedStart

theorem prior_stored (ha : FixedData A P) (he : 0 < ε) :
    priorColumn (circuit P ε) = ((circuit P ε).U P.pre).mulVec (beforeStart P) := by
  rw [priorColumn,last_read ha he,Matrix.inv_eq_right_inv (root_right ha)]; rfl

theorem beforeStart_eq (P : Preset m n h) :
    beforeStart P = P.E⁻¹ • storedStart := by
  ext i; fin_cases i <;>
    simp [beforeStart,axisBoost,storedStart,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem start_pre (ha : FixedData A P) :
    Lorentz (asReal (beforeStart P)) ∧ (startTime P:ℝ) ≤ asReal (beforeStart P) 0 := by
  have ht := energy ha
  rw [beforeStart_eq,as_smul]
  refine ⟨lor_smul (by positivity) lor_stored,le_of_eq ?_⟩
  simp [startTime,asReal,storedStart]

end PolyCircuit
end OpenLoop
end
