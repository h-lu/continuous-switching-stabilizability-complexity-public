module

public import OpenSwitch.Proofs.Spectral
public import OpenSwitch.Proofs.Shift
/-! Nonnegative matrices, Metzler flows, and weighted coordinate bounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {B D : Mat d} {v x y : Vec d} {t : ℝ}

def EntryNN (B : Mat d) := ∀ i j, 0 ≤ B i j

theorem EntryNN.one : EntryNN (1 : Mat d) := by
  intro i j; rw [Matrix.one_apply]; split <;> simp

theorem EntryNN.mul (hb : EntryNN B) (hd : EntryNN D) : EntryNN (B*D) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hb i k) (hd k j)

theorem EntryNN.pow (hb : EntryNN B) (l : ℕ) : EntryNN (B ^ l) := by
  induction l with
  | zero => rw [pow_zero]; exact .one
  | succ l ih => rw [pow_succ]; exact ih.mul hb

theorem EntryNN.smul (hb : EntryNN B) (ht : 0 ≤ t) : EntryNN (t • B) :=
  fun i j => mul_nonneg ht (hb i j)

theorem EntryNN.add (hb : EntryNN B) (hd : EntryNN D) : EntryNN (B+D) :=
  fun i j => add_nonneg (hb i j) (hd i j)

theorem EntryNN.exp (hb : EntryNN B) : EntryNN (NormedSpace.exp B) := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  intro i j
  have hc : Continuous (fun M : Mat d => M i j) := by fun_prop
  apply ge_of_tendsto' (hc.continuousAt.tendsto.comp
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) B).hasSum)
  intro s
  simp only [Function.comp_apply,Matrix.sum_apply]
  exact Finset.sum_nonneg fun k _ => (hb.pow k).smul (by positivity) i j

theorem Metzler.flow (hb : Metzler B) (ht : 0 ≤ t) : EntryNN (OpenLoop.flow B t) := by
  let r := ∑ i, |B i i|
  have hn : EntryNN (B+r • (1 : Mat d)) := by
    intro i j
    by_cases he : i = j
    · subst j
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      have h : |B i i| ≤ r := Finset.single_le_sum (f := fun j => |B j j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_le_abs (B i i)]
    · simp [he,hb i j he]
  have h : EntryNN (OpenLoop.flow (B+r • (1 : Mat d)) t) := (hn.smul ht).exp
  rw [flow_translate] at h
  intro i j
  exact nonneg_of_mul_nonneg_right (h i j) (Real.exp_pos _)

theorem EntryNN.mono (hb : EntryNN B) (h : ∀ i, x i ≤ y i) (i : Fin d) :
    B.mulVec x i ≤ B.mulVec y i :=
  Finset.sum_le_sum (s := Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (h j) (hb i j)

theorem EntryNN.vec (hb : EntryNN B) (h : ∀ i, 0 ≤ x i) (i : Fin d) : 0 ≤ B.mulVec x i :=
  Finset.sum_nonneg (s := Finset.univ) fun j _ => mul_nonneg (hb i j) (h j)

theorem EntryNN.norm_vec (hb : EntryNN B) (x : CVec d) (i : Fin d) :
    ‖(complexify B).mulVec x i‖ ≤ B.mulVec (fun j => ‖x j‖) i := by
  unfold Matrix.mulVec dotProduct
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro j _
  change ‖(B i j:ℂ) * x j‖ = _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb i j)]

theorem radius_witness [NeZero d] (B : Mat d) : ∃ z ∈ eig B, radius B = ‖z‖ := by
  obtain ⟨z,hz,h⟩ := (eig_compact B).exists_isMaxOn (eig_nonempty B) continuous_norm.continuousOn
  exact ⟨z,hz,(IsGreatest.csSup_eq (s := (fun z => ‖z‖) '' eig B)
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact h hw⟩)⟩

theorem EntryNN.max_coord [NeZero d] (hb : EntryNN B) (hv : ∀ i, 0 < v i) :
    ∃ i, radius B * v i ≤ B.mulVec v i := by
  obtain ⟨z,hz,hρ⟩ := radius_witness B
  obtain ⟨x,hx,he⟩ := eig_iff.mp hz
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => ‖x i‖ / v i) Finset.univ_nonempty
  let c := ‖x i‖ / v i
  have hc (j : Fin d) : ‖x j‖ ≤ c * v j :=
    (div_le_iff₀ (hv j)).mp (hi j (Finset.mem_univ j))
  have hcp : 0 < c := by
    by_contra! h
    exact hx (funext fun j => norm_le_zero_iff.mp
      ((hc j).trans (mul_nonpos_of_nonpos_of_nonneg h (hv j).le)))
  have hl := (hb.norm_vec x i).trans (hb.mono (y := c • v) hc i)
  rw [he,Pi.smul_apply,norm_smul,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,
    ← hρ,← show c * v i = ‖x i‖ from div_mul_cancel₀ _ (hv i).ne',mul_left_comm] at hl
  exact ⟨i,le_of_mul_le_mul_left hl hcp⟩

theorem EntryNN.radius_lt [NeZero d] (hb : EntryNN B) (hv : ∀ i, 0 < v i)
    (h : ∀ i, B.mulVec v i < t * v i) : radius B < t := by
  obtain ⟨i,hi⟩ := hb.max_coord hv
  exact lt_of_mul_lt_mul_right (hi.trans_lt (h i)) (hv i).le

theorem EntryNN.radius_le [NeZero d] (hb : EntryNN B) (hv : ∀ i, 0 < v i)
    (h : ∀ i, B.mulVec v i ≤ t * v i) : radius B ≤ t := by
  obtain ⟨i,hi⟩ := hb.max_coord hv
  exact le_of_mul_le_mul_right (hi.trans (h i)) (hv i)

theorem Legal.endpoint_nn {L : Family m d} {w : Word d} {c : Timing}
    (h : Legal L .listed c w) (hm : ∀ i, Metzler (L i)) : EntryNN (endpoint w) := by
  induction w with
  | nil => rw [endpoint_nil]; exact .one
  | cons a w ih =>
    obtain ⟨⟨ha,i,hi⟩,hw⟩ := legal_cons.mp h
    rw [endpoint_cons,hi]
    exact (ih hw).mul ((hm i).flow ha.1.le)

end OpenLoop
end
