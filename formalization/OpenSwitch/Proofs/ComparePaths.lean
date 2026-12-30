module

public import OpenSwitch.Proofs.ArrowState
/-! Positivity and pointwise comparison for lifted arrow trajectories. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {M : Mat n} {a b t h : ℝ} {q z : ℝ → Vec n} {p : Vec n} {y : ℝ → ℝ}

@[simp] theorem quad_zero (M : Mat n) : quad M 0 = 0 := by simp [quad]
@[simp] theorem total_zero (hz : z 0 = 0) : total z 0 = 0 := by simp [total,hz]

namespace ArrowPath

theorem pos (H : ArrowPath M a b q z y 0 t) (ht : 0 ≤ t)
    (hM : Symmetric M) (hab : b ≤ a) (hz : z 0 = 0) (hy : y 0 = 1)
    (hp : ∀ r ∈ Icc 0 t, (∀ i, 0 ≤ z r i) → 0 ≤ quad M (z r)) :
    ∀ r ∈ Icc 0 t, 0 < y r := by
  have hc := H.yline.cont ht
  let S := {r | r ∈ Icc 0 t ∧ y r = 0}
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hc continuousOn_const) fun _ hr => hr.1
  have tryZero (r : ℝ) (hr : r ∈ Icc 0 t) (h : y r ≤ 0) : ∃ u ∈ S, u ≤ r := by
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hr.1
      (hc.mono (Icc_subset_Icc_right hr.2)) (show (0:ℝ) ∈ Icc (y r) (y 0) from
        ⟨h,hy ▸ zero_le_one⟩)
    exact ⟨u,⟨⟨hu.1,hu.2.trans hr.2⟩,he⟩,hu.2⟩
  intro r hr
  by_contra! he
  obtain ⟨v,hv,_⟩ := tryZero r hr he
  obtain ⟨u,hu,hmin⟩ := hk.exists_isLeast ⟨v,hv⟩
  obtain ⟨⟨hu₀,hut⟩,hyu⟩ := hu
  have hyp (s : ℝ) (hs : s ∈ Icc 0 u) : 0 ≤ y s := by
    by_contra! hneg
    obtain ⟨w,hw,hws⟩ := tryZero s ⟨hs.1,hs.2.trans hut⟩ hneg.le
    exact hneg.ne ((le_antisymm hs.2 ((hmin hw).trans hws)) ▸ hyu)
  have hqp (s : ℝ) (hs : s ∈ Icc 0 u) : 0 ≤ quad M (z s) :=
    hp s ⟨hs.1,hs.2.trans hut⟩ ((H.restrict le_rfl hs.1 (hs.2.trans hut)).z_nonneg
      hs.1 (by simp [hz]) (fun w hw => hyp w ⟨hw.1,hw.2.trans hs.2⟩))
  have he₁ := ((H.restrict le_rfl hu₀ hut).energy_line hM).lower hu₀ (-2*b)
    (fun s hs => le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) (hqp s hs)))
  simp only [energy,hz,hyu,hy,quad_zero,one_pow,sub_zero,mul_one,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_sub] at he₁
  exact (Real.exp_pos _).not_ge (he₁.trans (neg_nonpos.mpr (hqp u ⟨hu₀,le_rfl⟩)))

theorem const_q (H : ArrowPath M a b (fun _ => p) z y 0 t) (ht : 0 ≤ t)
    (hz : z 0 = 0) : quad M (z t) = quad M p * total z t ^ 2 := by
  rw [H.const_z ht (by simp [total,hz]),quad_smul,mul_comm]

theorem const_pos (H : ArrowPath M a b (fun _ => p) z y 0 t) (ht : 0 ≤ t)
    (hM : Symmetric M) (hab : b ≤ a) (hz : z 0 = 0) (hy : y 0 = 1)
    (hp : 0 ≤ quad M p) : ∀ r ∈ Icc 0 t, 0 < y r := by
  refine H.pos ht hM hab hz hy (fun r hr _ => ?_)
  rw [(H.restrict le_rfl hr.1 hr.2).const_q hr.1 hz]
  exact mul_nonneg hp (sq_nonneg _)

theorem total_nonneg (H : ArrowPath M a b q z y 0 t) (_ht : 0 ≤ t)
    (hz : z 0 = 0) (hy : ∀ r ∈ Icc 0 t, 0 < y r) :
    ∀ r ∈ Icc 0 t, 0 ≤ total z r := by
  intro r hr
  exact Finset.sum_nonneg fun i _ =>
    (H.restrict le_rfl hr.1 hr.2).z_nonneg hr.1 (by simp [hz])
      (fun v hv => (hy _ ⟨hv.1,hv.2.trans hr.2⟩).le) i


theorem compare {N : Mat m} {w : ℝ → Vec m} {v : ℝ → ℝ} {u : Vec m}
    (H : ArrowPath M a b q z y 0 t) (P : ArrowPath N a b (fun _ => u) w v 0 t)
    (ht : 0 ≤ t) (hM : Symmetric M) (hN : Symmetric N) (hab : b ≤ a)
    (hz : z 0 = 0) (hy : y 0 = 1) (hw : w 0 = 0) (hv : v 0 = 1)
    (hu : 0 ≤ quad N u)
    (hp : ∀ r ∈ Icc 0 t, (∀ i, 0 ≤ z r i) → quad N u * total z r ^ 2 ≤ quad M (z r)) :
    0 < v t ∧ v t ≤ y t := by
  have hy' := H.pos ht hM hab hz hy fun r hr hzr =>
    (mul_nonneg hu (sq_nonneg _)).trans (hp r hr hzr)
  have hv' := P.const_pos ht hN hab hw hv hu
  have hdiv := (H.yline.cont ht).div (P.yline.cont ht) (fun r hr => (hv' _ hr).ne')
  obtain ⟨l,hl,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hdiv
  let c := y l / v l
  have hc : 0 < c := div_pos (hy' _ hl) (hv' _ hl)
  have hcmin (r : ℝ) (hr : r ∈ Icc 0 t) : c * v r ≤ y r := (le_div_iff₀ (hv' _ hr)).mp (hmin hr)
  have he : c * v l = y l := div_mul_cancel₀ _ (hv' _ hl).ne'
  have hmass (r : ℝ) (hr : r ∈ Icc 0 t) : c * total w r ≤ total z r := by
    have h := ((H.total_line.sub (P.total_line.scale c)).restrict le_rfl hr.1 hr.2).lower hr.1
      (-a) (by
        intro s hs
        linarith only [hcmin s ⟨hs.1,hs.2.trans hr.2⟩])
    rw [total_zero hw,total_zero hz,mul_zero,sub_self,mul_zero] at h
    exact sub_nonneg.mp h
  have hq (r : ℝ) (hr : r ∈ Icc 0 t) : c^2 * quad N (w r) ≤ quad M (z r) := by
    have hzr := (H.restrict le_rfl hr.1 hr.2).z_nonneg hr.1
      (by simp [hz]) (fun s hs => (hy' _ ⟨hs.1,hs.2.trans hr.2⟩).le)
    rw [(P.restrict le_rfl hr.1 hr.2).const_q hr.1 hw,mul_left_comm,← mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg hc.le (P.total_nonneg ht hw hv' r hr)) (hmass r hr) _) hu).trans
      (hp r hr hzr)
  have hs := (H.energy_line hM).sub ((P.energy_line hN).scale (c^2))
  have hf := (hs.restrict le_rfl hl.1 hl.2).lower hl.1 (-2*b) (by
    intro r hr
    linarith only [mul_le_mul_of_nonneg_left (hq r ⟨hr.1,hr.2.trans hl.2⟩) (sub_nonneg.mpr hab)])
  simp only [energy,hz,hw,hy,hv,one_pow,quad_zero,sub_zero,mul_one,← he,mul_pow] at hf
  have hh : 1 ≤ c^2 := sub_nonpos.mp
    (nonpos_of_mul_nonpos_right (hf.trans (by linarith only [hq l hl])) (Real.exp_pos _))
  have hh' : 1 ≤ c := (sq_le_sq₀ zero_le_one hc.le).mp (by simpa using hh)
  exact ⟨hv' _ ⟨ht,le_rfl⟩,(le_mul_of_one_le_left (hv' _ ⟨ht,le_rfl⟩).le hh').trans
    (hcmin t ⟨ht,le_rfl⟩)⟩


theorem modes (H : ArrowPath M a b (fun _ => p) z y 0 t)
    (ht : 0 ≤ t) (hz : z 0 = 0) (hy : y 0 = 1)
    {l : ℝ} (hl : (l+a)*(l+b) = quad M p) :
    (l+b)*total z t + y t = Real.exp (l*t) ∧
    y t - (l+a)*total z t = Real.exp (-(l+a+b)*t) := by
  have h := H.const_line hz
  have hf := ((H.total_line.scale (l+b)).add h).exact_growth ht l
    (by intro r _; rw [← hl]; ring)
  have hg := (h.sub (H.total_line.scale (l+a))).exact_growth ht (-(l+a+b))
    (by intro r _; rw [← hl]; ring)
  simpa only [hy,total_zero hz,sub_zero,mul_zero,zero_add,mul_one] using And.intro hf hg

theorem lower_exp (H : ArrowPath M a b (fun _ => p) z y 0 t) (ht : 0 ≤ t)
    (hM : Symmetric M) (hab : b ≤ a) (hz : z 0 = 0) (hy : y 0 = 1)
    (hp : 0 ≤ quad M p) : Real.exp (root a b (quad M p) * t) ≤ 2 * y t := by
  have hr := H.total_nonneg ht hz (H.const_pos ht hM hab hz hy hp) t ⟨ht,le_rfl⟩
  obtain ⟨hf,hg⟩ := H.modes ht hz hy (root_eq hp)
  rw [← hf]
  have hg' := (Real.exp_pos _).trans_eq hg.symm
  linarith only [mul_le_mul_of_nonneg_right hab hr,hg']

theorem boundary (H : ArrowPath M 1 b (fun _ => p) z y 0 t) (ht : 0 ≤ t)
    (hz : z 0 = 0) (hy : y 0 = 1) (hb : 0 < b) (hp : quad M p = b) :
    y t = (1 + b * Real.exp (-(1+b)*t))/(1+b) := by
  obtain ⟨hf,hg⟩ := H.modes ht hz hy (l := 0) (by rw [hp]; ring)
  simp only [zero_add,zero_mul,Real.exp_zero] at hf hg
  apply (eq_div_iff (by positivity : (1:ℝ)+b ≠ 0)).mpr
  rw [← hg]
  linarith only [hf]

end ArrowPath
end OpenLoop
end
