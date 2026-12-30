module

public import OpenSwitch.Proofs.ArrowSpectrum
public import OpenSwitch.Proofs.ACLine

/-!
# The lifted arrow dynamics

We obtain z by solving the transpose system and then mapping (z,y) to (Mz,y).
The lift is valid even when M is singular.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem Coeff.transpose {A : Signal d} {K : ℝ} (h : Coeff A K) :
    Coeff (fun t => (A t).transpose) K := by
  have ht : Continuous (Matrix.transpose : Mat d → Mat d) := continuous_id.matrix_transpose
  refine ⟨ht.measurable.comp_aemeasurable h.meas,h.nonneg,fun r hr => ?_⟩
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.l2_opNorm_conjTranspose]
  exact h.bound r hr

def arrowMap (M : Mat n) : Vec (n+1) →L[ℝ] Vec (n+1) :=
  (border M 0 0 1).mulVecLin.toContinuousLinearMap

@[simp] theorem map_top (M : Mat n) (x : Vec (n+1)) (i : Fin n) :
    arrowMap M x i.castSucc = M.mulVec (front x) i := by
  change (border M 0 0 1).mulVec x _ = _
  simp [border_mul_top]

@[simp] theorem map_front (M : Mat n) (x : Vec (n+1)) :
    front (arrowMap M x) = M.mulVec (front x) := funext fun i => map_top _ _ i

@[simp] theorem map_last (M : Mat n) (x : Vec (n+1)) :
    arrowMap M x (Fin.last n) = x (Fin.last n) := by
  change (border M 0 0 1).mulVec x _ = _
  simp [border_mul_last]

@[simp] theorem front_unit : front (unit (Fin.last n) : Vec (n+1)) = 0 := by
  ext i
  simp [unit,front,Ne.symm (Fin.castSucc_ne_last i)]

@[simp] theorem map_unit (M : Mat n) :
    arrowMap M (unit (Fin.last n)) = unit (Fin.last n) := by
  ext i
  cases i using Fin.lastCases
  · simp
  · rw [map_top,front_unit, Matrix.mulVec_zero]
    simp [unit,eq_comm]

variable {M : Mat n} {a b s t K : ℝ} {p : Vec n}
  {A : Signal (n+1)} {x : ℝ → Vec (n+1)} {q z : ℝ → Vec n} {y : ℝ → ℝ}

theorem transpose_arrow :
    (arrow M a b p).transpose =
      border ((-a) • (1 : Mat n)) p (M.mulVec p) (-b) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.transpose_apply,arrow,Matrix.one_apply,eq_comm]

theorem transpose_arrow_top (M : Mat n) (a b : ℝ) (p : Vec n) (x : Vec (n+1)) :
    front ((arrow M a b p).transpose.mulVec x) = (-a) • front x + x (Fin.last n) • p := by
  ext i
  rw [front,transpose_arrow,border_mul_top,Matrix.smul_mulVec,Matrix.one_mulVec]
  simp [mul_comm]

theorem transpose_arrow_last (hM : Symmetric M) (a b : ℝ) (p : Vec n) (x : Vec (n+1)) :
    (arrow M a b p).transpose.mulVec x (Fin.last n) =
      p ⬝ᵥ M.mulVec (front x) - b * x (Fin.last n) := by
  rw [transpose_arrow,border_mul_last,dotProduct_comm,hM.swap_dot,neg_mul,← sub_eq_add_neg]

theorem arrowMap_comm (hM : Symmetric M) (a b : ℝ) (p : Vec n) (x : Vec (n+1)) :
    arrowMap M ((arrow M a b p).transpose.mulVec x) = (arrow M a b p).mulVec (arrowMap M x) := by
  ext i
  cases i using Fin.lastCases with
  | last => rw [map_last,transpose_arrow_last hM,arrow_last,map_front,map_last]
  | cast i =>
    rw [map_top,transpose_arrow_top,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
      arrow_top,map_top,map_last]
    simp [mul_comm]

def zRhs (a : ℝ) (q z : ℝ → Vec n) (y : ℝ → ℝ) (r : ℝ) : Vec n :=
  (-a) • z r + y r • q r

structure ArrowPath (M : Mat n) (a b : ℝ) (q z : ℝ → Vec n) (y : ℝ → ℝ)
    (s t : ℝ) : Prop where
  simplex : ∀ r ∈ Icc s t, Simplex (q r)
  zline : ∀ i, ACLine s t (fun r => z r i) (fun r => zRhs a q z y r i)
  yline : ACLine s t y (fun r => q r ⬝ᵥ M.mulVec (z r) - b * y r)

theorem lift_arrow (hM : Symmetric M) (ha : Coeff A K) (hs : 0 ≤ s)
    (hq : ∀ r, s ≤ r → Simplex (q r) ∧ A r = arrow M a b (q r)) (v : Vec (n+1)) :
    ∃ z y, z s = front v ∧ y s = v (Fin.last n) ∧
      (∀ t, s ≤ t → ArrowPath M a b q z y s t) ∧
      ∀ x, Solves A s x → x s = arrowMap M v →
        ∀ t, s ≤ t → front (x t) = M.mulVec (z t) ∧ x t (Fin.last n) = y t := by
  obtain ⟨u,hu,hu₀⟩ := (ha.transpose.fundamental s hs).1 v
  refine ⟨fun r => front (u r),fun r => u r (Fin.last n),congrArg front hu₀,congrFun hu₀ _,?_,?_⟩
  · intro t ht
    have H : StateOn (fun r => (A r).transpose) u s t := hu t ht
    refine ⟨fun r hr => (hq r hr.1).1,fun i => (H.coord i.castSucc).cong ?_,
      (H.coord (Fin.last n)).cong ?_⟩
    · intro r hr
      rw [(hq r hr.1).2]
      exact congrFun (transpose_arrow_top M a b (q r) (u r)) i
    · intro r hr
      rw [(hq r hr.1).2,transpose_arrow_last hM]
  · intro x hx hx₀ t ht
    have H : StateOn (fun r => (A r).transpose) u s t := hu t ht
    have h : StateOn A (fun r => arrowMap M (u r)) s t :=
      H.map (arrowMap M) (fun r hr => by rw [(hq r hr.1).2,arrowMap_comm hM])
    have he := h.unique (hx t ht) ha hs ht (by rw [hu₀,hx₀])
    rw [← he,map_front,map_last]
    exact ⟨rfl,rfl⟩

theorem lift_unit (hM : Symmetric M) (ha : Coeff A K)
    (hq : ∀ r, 0 ≤ r → Simplex (q r) ∧ A r = arrow M a b (q r))
    (hx : Solves A 0 x) (hx₀ : x 0 = unit (Fin.last n)) :
    ∃ z, z 0 = 0 ∧ ∀ t, 0 ≤ t →
      ArrowPath M a b q z (fun r => x r (Fin.last n)) 0 t := by
  obtain ⟨z,y,hz,_,hp,he⟩ := lift_arrow hM ha le_rfl hq (unit (Fin.last n))
  have hy (r : ℝ) (hr : 0 ≤ r) : x r (Fin.last n) = y r :=
    (he x hx (by rwa [map_unit]) r hr).2
  refine ⟨z,hz.trans front_unit,fun t ht => ?_⟩
  have h := hp t ht
  have hxy : ACLine 0 t (fun r => x r (Fin.last n))
      (fun r => q r ⬝ᵥ M.mulVec (z r) - b * x r (Fin.last n)) := by
    have hs : StateOn A x 0 t := hx t ht
    refine (hs.coord (Fin.last n)).cong ?_
    intro r hr
    rw [(hq r hr.1).2,arrow_last,(he x hx (by rwa [map_unit]) r hr.1).1]
  refine ⟨h.simplex,fun i => (h.zline i).cong ?_,hxy⟩
  intro r hr
  simp only [zRhs,hy r hr.1]


def total (z : ℝ → Vec n) (r : ℝ) := ∑ i, z r i
def energy (M : Mat n) (z : ℝ → Vec n) (y : ℝ → ℝ) (r : ℝ) :=
  (y r)^2 - quad M (z r)

namespace ArrowPath

theorem restrict (h : ArrowPath M a b q z y s t) {u v : ℝ}
    (hu : s ≤ u) (huv : u ≤ v) (hv : v ≤ t) : ArrowPath M a b q z y u v :=
  ⟨fun r hr => h.simplex r (Icc_subset_Icc hu hv hr),
    fun i => (h.zline i).restrict hu huv hv,h.yline.restrict hu huv hv⟩

theorem total_line (h : ArrowPath M a b q z y s t) :
    ACLine s t (total z) (fun r => -a * total z r + y r) := by
  refine (ACLine.sum (f := z) (v := zRhs a q z y) h.zline).cong ?_
  intro r hr
  simp [zRhs,Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,← Finset.mul_sum,
    (h.simplex _ hr).2,total]

theorem quad_line (h : ArrowPath M a b q z y s t) (hM : Symmetric M) :
    ACLine s t (fun r => quad M (z r))
      (fun r => -2*a*quad M (z r) + 2*y r*(q r ⬝ᵥ M.mulVec (z r))) := by
  let f (r : ℝ) := zRhs a q z y r
  have hx := ACLine.sum
    (f := fun r i => z r i * M.mulVec (z r) i)
    (v := fun r i => f r i * M.mulVec (z r) i + z r i * M.mulVec (f r) i)
    (fun i => (h.zline i).mul (ACLine.mulVec (x := z) (y := f) h.zline M i))
  refine hx.cong ?_
  intro r _
  rw [Finset.sum_add_distrib]
  change f r ⬝ᵥ M.mulVec (z r) + z r ⬝ᵥ M.mulVec (f r) =
    -2*a*(z r ⬝ᵥ M.mulVec (z r)) + 2*y r*(q r ⬝ᵥ M.mulVec (z r))
  rw [hM.swap_dot (z r) (f r)]
  simp only [f,zRhs,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

theorem energy_line (h : ArrowPath M a b q z y s t) (hM : Symmetric M) :
    ACLine s t (energy M z y)
      (fun r => -2*b*energy M z y r + 2*(a-b)*quad M (z r)) := by
  refine (h.yline.sq.sub (h.quad_line hM)).cong ?_
  intro r _
  unfold energy
  ring

theorem z_nonneg (h : ArrowPath M a b q z y s t) (hst : s ≤ t)
    (hz : ∀ i, 0 ≤ z s i) (hy : ∀ r ∈ Icc s t, 0 ≤ y r) (i : Fin n) : 0 ≤ z t i := by
  refine (mul_nonneg (Real.exp_pos _).le (hz i)).trans
    ((h.zline i).lower hst (-a) (fun r hr => ?_))
  exact le_add_of_nonneg_right (mul_nonneg (hy r hr) ((h.simplex r hr).1 i))

theorem const_z (h : ArrowPath M a b (fun _ => p) z y s t) (hst : s ≤ t)
    (hz : z s = total z s • p) : z t = total z t • p := by
  ext i
  have hi := congrFun hz i
  simp only [Pi.smul_apply,smul_eq_mul] at hi ⊢
  have he := ((h.zline i).sub (h.total_line.scale (p i))).exact_growth hst (-a)
    (by intro r _; simp only [zRhs,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)
  rw [hi,mul_comm (total z s),sub_self,mul_zero] at he
  exact (sub_eq_zero.mp he).trans (mul_comm _ _)

theorem const_line (h : ArrowPath M a b (fun _ => p) z y 0 t)
    (hz : z 0 = 0) :
    ACLine 0 t y (fun r => quad M p * total z r - b * y r) := by
  refine h.yline.cong ?_
  intro r hr
  have he := (h.restrict le_rfl hr.1 hr.2).const_z hr.1 (by simp [total,hz])
  rw [he,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,mul_comm]
  rfl

end ArrowPath
end OpenLoop
end
