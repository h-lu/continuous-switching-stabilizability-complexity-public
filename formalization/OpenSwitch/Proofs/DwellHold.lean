module

public import OpenSwitch.Proofs.DwellPotential

/-! Positive trajectories on individual listed holds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem flow_state (B : Mat d) (x : Vec d) (t : ℝ) :
    StateOn (fun _ => B) (fun r => (flow B r).mulVec x) 0 t := by
  have hh : MatrixOn (fun _ => B) (flow B) 0 t :=
    ⟨(flow_contDiff B).contDiffOn.absolutelyContinuousOnInterval,.of_forall (flow_deriv B)⟩
  exact hh.state _

theorem arrow_metzler {M : Mat n} (he : EntryNN M) (a b : ℝ) (i : Fin n) :
    Metzler (arrows M a b i) := by
  intro j k h
  cases j using Fin.lastCases <;> cases k using Fin.lastCases
  · exact (h rfl).elim
  · simp [arrows,arrow,unit]; split <;> norm_num
  · rw [arrows,arrow,border_tr,mul_unit]; exact he _ _
  · simp [arrows,arrow,show _ ≠ _ from fun hf => h (congrArg (Fin.castSucc (n := n)) hf)]

namespace Dwell

def Good (M : Mat n) (x : Vec (n+1)) :=
  (∀ i, 0 ≤ x i) ∧ 0 < (x (Fin.last n))^2 - quad M (front x)

structure Hold (M : Mat n) (u v : ℝ) (i : Fin n) (z : ℝ → Vec n) (y : ℝ → ℝ) (T : ℝ) : Prop where
  path : ArrowPath M u v (fun _ => unit i) z y 0 T
  nonneg : ∀ r ∈ Icc 0 T, ∀ j, 0 ≤ z r j
  ypos : ∀ r ∈ Icc 0 T, 0 < y r
  epos : ∀ r ∈ Icc 0 T, 0 < energy M z y r
  smooth : ContDiff ℝ 1 (energy M z y)

variable {M : Mat n} {u v h T : ℝ} {i : Fin n} {z : ℝ → Vec n} {y : ℝ → ℝ} {x : Vec (n+1)}

theorem Data.hold (D : Data M u v h) (hx : Good M x) (T : ℝ) (ht : 0 ≤ T) (i : Fin n) :
    ∃ z y, Hold M u v i z y T ∧ z 0 = front x ∧ y 0 = x (Fin.last n) ∧
      (flow (arrows M u v i) T).mulVec (arrowMap M x) = arrowMap M (arrowVec (z T) (y T)) := by
  let B := arrows M u v i
  let X (r : ℝ) := (flow B.transpose r).mulVec x
  let z (r : ℝ) := front (X r)
  let y (r : ℝ) := X r (Fin.last n)
  have hx₀ : X 0 = x := by simp [X,flow_zero]
  have hs : StateOn (fun _ => B.transpose) X 0 T := flow_state _ _ _
  have hp : ArrowPath M u v (fun _ => unit i) z y 0 T := by
    refine ⟨fun _ _ => Simplex.unit _,fun j => (hs.coord j.castSucc).cong ?_,
      (hs.coord (Fin.last n)).cong ?_⟩
    · intro r _
      exact congrFun (transpose_arrow_top M u v (unit i) (X r)) _
    · intro r _
      exact transpose_arrow_last D.sym u v (unit i) (X r)
  have hb : Metzler B.transpose :=
    fun j k hne => arrow_metzler (M := M) (fun l m => (D.entry l m).1) u v i k j hne.symm
  have hn (r : ℝ) (hr : 0 ≤ r) (j) : 0 ≤ X r j := (hb.flow hr).vec hx.1 j
  have hzn (r : ℝ) (hr : r ∈ Icc 0 T) (j : Fin n) : 0 ≤ z r j := hn r hr.1 j.castSucc
  have hwe : 0 < energy M z y 0 := by simpa only [energy,z,y,hx₀] using hx.2
  have hw (r : ℝ) (hr : r ∈ Icc 0 T) : 0 < energy M z y r := by
    refine lt_of_lt_of_le (mul_pos (Real.exp_pos _) hwe)
      (((hp.restrict le_rfl hr.1 hr.2).energy_line D.sym).lower hr.1 (-2*v) ?_)
    intro s hs
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr D.le))
      (D.quad_pos (hzn s ⟨hs.1,hs.2.trans hr.2⟩)))
  have hy (r : ℝ) (hr : r ∈ Icc 0 T) : 0 < y r := by
    have h := hw r hr
    unfold energy at h
    have hl : 0 ≤ y r := hn r hr.1 _
    exact lt_of_le_of_ne hl (by intro he; rw [← he] at h; linarith [D.quad_pos (hzn r hr)])
  refine ⟨z,y,⟨hp,hzn,hy,hw,?_⟩,congrArg front hx₀,congrFun hx₀ _,?_⟩
  · have hd : ContDiff ℝ 1 X := (act x).contDiff.comp (flow_contDiff B.transpose)
    unfold energy z y front quad Matrix.mulVec dotProduct
    fun_prop
  · have hh : StateOn (fun _ => B) (fun r => arrowMap M (X r)) 0 T :=
      hs.map (arrowMap M) (fun r _ => arrowMap_comm D.sym u v (unit i) _)
    have he := (flow_state B (arrowMap M x) T).unique hh (const_coeff B) le_rfl ht
      (by simp [hx₀,flow_zero])
    rw [show arrowVec (z T) (y T) = X T by
      ext j; cases j using Fin.lastCases <;> simp [z,y,front]]
    exact he

theorem Hold.end_good (H : Hold M u v i z y T) (ht : 0 ≤ T) :
    Good M (arrowVec (z T) (y T)) := by
  constructor
  · intro j
    cases j using Fin.lastCases with
    | last => rw [arrowVec_last]; exact (H.ypos _ ⟨ht,le_rfl⟩).le
    | cast j => rw [arrowVec_cast]; exact H.nonneg T ⟨ht,le_rfl⟩ j
  · rw [arrowVec_last,arrowVec_front]
    exact H.epos T ⟨ht,le_rfl⟩


def slopeH (M : Mat n) (u v : ℝ) (z : ℝ → Vec n) (y : ℝ → ℝ) (r : ℝ) :=
  (-u*total z r + y r) + coeff u v *
    ((-2*v*energy M z y r + 2*(u-v)*quad M (z r))/(2*Real.sqrt (energy M z y r)))

theorem Hold.line (P : Hold M u v i z y T) (ht : 0 ≤ T) (D : Data M u v h) :
    ACLine 0 T (fun r => H M u v (z r) (y r)) (slopeH M u v z y) :=
  P.path.total_line.add (((P.path.energy_line D.sym).sqrt ht P.smooth.contDiffOn P.epos).scale _)

theorem Hold.slope (P : Hold M u v i z y T) (D : Data M u v h) {r : ℝ} (hr : r ∈ Icc 0 T) :
    gap M h (z r) ≤ 2*y r*slopeH M u v z y r := by
  have he := P.epos r hr
  exact D.H_algebra (Real.sqrt_pos.mpr he) (P.ypos r hr) (Real.sq_sqrt he.le)
    (sub_nonneg.mp (D.test _ (P.nonneg r hr)))

theorem Hold.slope_bound (P : Hold M u v i z y T) (D : Data M u v h) (hT : T ≤ 1)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    gap M h (z r) ≤ 2 * (Real.exp (1 / Real.sqrt h) * y 0) * slopeH M u v z y r := by
  have hle (s : ℝ) (hs : s ∈ Icc 0 r) :
      unit i ⬝ᵥ M.mulVec (z s) - v*y s ≤ 1/Real.sqrt h * y s := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans hr.2⟩
    rw [unit_dot]
    exact (sub_le_self _ (mul_pos D.pos (P.ypos s hs')).le).trans
      ((D.column (P.nonneg _ hs') i).2.trans
        (D.mass_le (P.nonneg _ hs') (P.ypos _ hs') (P.epos _ hs').le))
  have hy := (P.path.yline.restrict le_rfl hr.1 hr.2).upper hr.1 _ hle
  rw [sub_zero] at hy
  have hsl := P.slope D hr
  have hd := nonneg_of_mul_nonneg_right ((D.test _ (P.nonneg _ hr)).trans hsl)
    (mul_pos (by norm_num) (P.ypos _ hr))
  exact hsl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hy.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (by positivity) (hr.2.trans hT)))
        (P.ypos _ ⟨le_rfl,hr.1.trans hr.2⟩).le)) (by norm_num)) hd)

theorem Hold.pace (P : Hold M u v i z y T) (D : Data M u v h)
    {r : ℝ} (hr : r ∈ Icc 0 T) : y 0 ≤ Real.exp (u*r) * y r := by
  have hh := (ACLine.exponential 0 r u).mul (P.path.yline.restrict le_rfl hr.1 hr.2)
  have he := hh.lower hr.1 0 (by
    intro s hs
    rw [unit_dot]
    have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans hr.2⟩
    have hy := P.ypos s hs'
    have hz := (D.column (P.nonneg s hs') i).1
    linarith only [mul_nonneg (Real.exp_pos (u*s)).le
      (add_nonneg hz (mul_nonneg (sub_nonneg.mpr D.le) hy.le))])
  simpa using he

theorem Hold.separation (P : Hold M u v i z y T) (D : Data M u v h)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∃ a : ℝ, (t-s)*y 0 ≤ a ∧ Real.exp (u*t) • z t - Real.exp (u*s) • z s = a • unit i := by
  have hl (j : Fin n) : ACLine s t (fun r => Real.exp (u*r) * z r j)
      (fun r => Real.exp (u*r) * y r * unit i j) := by
    refine ((ACLine.exponential s t u).mul (P.path.restrict hs hst ht |>.zline j)).cong ?_
    intro r _
    simp only [zRhs,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨Real.exp (u*t)*z t i - Real.exp (u*s)*z s i,(hl i).rate hst ?_,?_⟩
  · intro r hr
    simpa [unit] using P.pace D (r := r) ⟨hs.trans hr.1,hr.2.trans ht⟩
  · ext j
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases h : i = j
    · subst j; simp [unit]
    · have hh := (hl j).exact_growth hst 0 (by intro r _; simp [unit,h])
      simp [unit,h,hh]

end Dwell
end OpenLoop
end
