module

public import OpenSwitch.Proofs.DwellPair
/-! Composition of lower bounds and passage to physical dwell time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Dwell

variable {M : Mat n} {u v h T s t Δ r : ℝ} {B C : Mat (n+1)}

def value (M : Mat n) (u v : ℝ) (x : Vec (n+1)) :=
  H M u v (front x) (x (Fin.last n))

def Expands (M : Mat n) (u v r t : ℝ) (B : Mat (n+1)) :=
  ∀ x, Good M x → ∃ y, Good M y ∧ B.mulVec (arrowMap M x) = arrowMap M y ∧
    Real.exp (r*t) * value M u v x ≤ value M u v y

theorem Expands.one (M : Mat n) (u v r : ℝ) : Expands M u v r 0 1 :=
  fun x hx => ⟨x,hx,by simp,by simp⟩

theorem Expands.mul (hb : Expands M u v r s B) (hc : Expands M u v r t C) :
    Expands M u v r (s+t) (C*B) := by
  intro x hx
  obtain ⟨y,hy,he,h⟩ := hb x hx
  obtain ⟨z,hz,hf,k⟩ := hc y hy
  refine ⟨z,hz,by rw [← Matrix.mulVec_mulVec,he,hf],?_⟩
  rw [mul_add,Real.exp_add,mul_comm (Real.exp _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans k

theorem Expands.pow (hb : Expands M u v r t B) (k : ℕ) : Expands M u v r (k*t) (B^k) := by
  induction k with
  | zero => simpa using Expands.one M u v r
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ']
    exact ih.mul hb

theorem Expands.flow_times (hb : Expands M u v r t (flow B t)) (k : ℕ) :
    Expands M u v r (k*t) (flow B (k*t)) := by
  induction k with
  | zero => simpa [flow_zero] using Expands.one M u v r
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,flow_add]
    simpa only [add_comm t] using hb.mul ih

theorem Data.short_step (D : Data M u v h) (hd : 0 < Δ) (ht : Δ/2 ≤ T) (ht' : T ≤ 1)
    (i : Fin n) : Expands M u v (gain u v h * Δ^2) T (flow (arrows M u v i) T) := by
  intro x hx
  have ht₀ : 0 ≤ T := by linarith
  obtain ⟨z,y,P,hz,hy,he⟩ := D.hold hx T ht₀ i
  refine ⟨_,P.end_good ht₀,he,?_⟩
  rw [value,value,arrowVec_front,arrowVec_last,← hz,← hy]
  exact (mul_le_mul_of_nonneg_right (bonus_exp D.bonus_pos hd ht ht')
    (D.H_nonneg (P.nonneg 0 ⟨le_rfl,ht₀⟩) _)).trans (P.short D ht₀ ht')

theorem Data.long_step (D : Data M u v h) (hd : 0 < Δ) (hd' : Δ ≤ 1) (ht : Δ ≤ T)
    (i : Fin n) : Expands M u v (gain u v h * Δ^2) T (flow (arrows M u v i) T) := by
  have ht₀ := hd.trans_le ht
  let k := ⌈T⌉₊
  have hk : (0:ℝ) < k := by exact_mod_cast (Nat.ceil_pos.mpr ht₀)
  have h₁ : Δ/2 ≤ T/k := by
    rw [le_div_iff₀ hk]
    have hlt : (k:ℝ) < T+1 := Nat.ceil_lt_add_one ht₀.le
    linarith only [mul_lt_mul_of_pos_left hlt hd,mul_le_of_le_one_left ht₀.le hd',ht]
  have h₂ : T/k ≤ 1 := (div_le_iff₀ hk).mpr (by simpa using Nat.le_ceil T)
  simpa only [mul_div_cancel₀ T hk.ne'] using (D.short_step hd h₁ h₂ i).flow_times k

theorem Data.word (D : Data M u v h) (hd : 0 < Δ) (hd' : Δ ≤ 1) {w : Word (n+1)}
    (hw : Legal (arrows M u v) .listed (.dwell Δ) w) :
    Expands M u v (gain u v h * Δ^2) (elapsed w) (endpoint w) := by
  induction w with
  | nil => simpa using Expands.one M u v (gain u v h * Δ^2)
  | cons a w ih =>
    obtain ⟨⟨ha,i,hi⟩,hw⟩ := legal_cons.mp hw
    rw [elapsed_cons,endpoint_cons,hi]
    exact (D.long_step hd hd' ha.2 i).mul (ih hw)


theorem Data.seed (D : Data M u v h) (hn : 0 < n) :
    ∃ x, Good M x ∧ 0 < value M u v x ∧ 0 < length₂ (arrowMap M x) := by
  let i : Fin n := ⟨0,hn⟩
  let x := arrowVec (unit i) 2
  have he : x (Fin.last n) = 2 := arrowVec_last _ _
  have hf : front x = unit i := arrowVec_front _ _
  have hp := Simplex.unit i
  have hq : quad M (unit i) = 1 := by
    change unit i ⬝ᵥ M.mulVec (unit i) = 1
    rw [unit_dot,mul_unit,D.diag]
  refine ⟨x,⟨?_,by rw [he,hf,hq]; norm_num⟩,?_,?_⟩
  · intro j
    cases j using Fin.lastCases with
    | last => rw [he]; norm_num
    | cast j => simp only [x,arrowVec_cast]; exact hp.1 j
  · rw [value,H,hf,hp.2]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg D.coefficient (Real.sqrt_nonneg _))
  · have hl := abs_le_length (arrowMap M x) (Fin.last n)
    rw [map_last,he] at hl
    exact lt_of_lt_of_le (by norm_num) hl

theorem Expands.norm (hb : Expands M u v r t B) (D : Data M u v h) (hn : 0 < n) :
    Real.exp (r*t) ≤ ‖B‖ := by
  obtain ⟨x,hx,hv,hx'⟩ := D.seed hn
  by_contra! h
  have hl := D.limit_pos
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hv (mul_pos hl hx'))
    ((div_lt_one (Real.exp_pos _)).mpr h)
  obtain ⟨y,hy,he,hg⟩ := hb.pow k x hx
  have hn' : ∀ i, 0 ≤ front y i := fun i => hy.1 _
  have hy' : 0 < y (Fin.last n) := by
    have hq := D.quad_pos hn'
    have hw := hy.2
    exact lt_of_le_of_ne (hy.1 _) (by intro e; rw [← e] at hw; linarith)
  have hh := D.H_le hn' hy' hy.2.le
  have hm := abs_le_length (arrowMap M y) (Fin.last n)
  rw [map_last,abs_of_pos hy',← he] at hm
  have hle := (hm.trans (length_mulVec_le _ _)).trans
    (mul_le_mul_of_nonneg_right (norm_pow_le _ _) hx'.le)
  have hpow := hg.trans (hh.trans (mul_le_mul_of_nonneg_left hle hl.le))
  rw [mul_left_comm r,Real.exp_nat_mul] at hpow
  rw [div_pow,div_lt_div_iff₀ (pow_pos (Real.exp_pos _) _) (mul_pos hl hx')] at hk
  linarith only [hpow,hk]

theorem Data.lower (D : Data M u v h) (hn : 0 < n) (hd : 0 < Δ) (hd' : Δ ≤ 1) :
    gain u v h * Δ^2 ≤ optimal (arrows M u v) .listed (.dwell Δ) := by
  apply (norm_glb hn _ _ (c := .dwell Δ) hd).2
  rintro _ ⟨w,hw,ht,rfl⟩
  rw [le_div_iff₀ ht,Real.le_log_iff_exp_le (endpoint_norm_pos w)]
  exact (D.word hd hd' hw).norm D hn

end Dwell

theorem translate_arrows (M : Mat n) (a b r : ℝ) :
    translate (-r) (arrows M a b) = arrows M (a+r) (b+r) := by
  ext i j k
  cases j using Fin.lastCases <;> cases k using Fin.lastCases <;>
    simp [translate,arrows,arrow,Matrix.one_apply,Ne.symm (Fin.castSucc_ne_last _)] <;>
    (try split) <;> ring

theorem graph_lower_cost {j : ℕ} {G : Graph n} (hG : Simple G) (hn : 0 < n)
    (hj : 2 ≤ j) (ha : 2 ≤ alpha G) :
    ∃ c : ℝ, 0 < c ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      c*Δ^2 ≤ optimal (realize (graphTable G j)) .listed (.dwell Δ) - graphRate G j := by
  let b : ℝ := graphB j
  let r := graphRate G j
  let h := 1/(alpha G:ℝ)
  let M := realMat (graphM G)
  have hh : 0 < h := one_div_pos.mpr (by exact_mod_cast alpha_pos G hn)
  have hl : h < 1 := (div_lt_iff₀ (by exact_mod_cast alpha_pos G hn : (0:ℝ) < alpha G)).mpr
    (by rw [one_mul]; exact_mod_cast ha)
  have hr : -b < r := root_gt (graph_b hj).2 hh
  have D : Dwell.Data M (1+r) (b+r) h := by
    refine ⟨hG.sym,graph_diag G,graph_entry G,?_,by linarith,add_le_add_left (graph_b hj).2 _,
      ?_,hl⟩
    · intro z hz
      apply sub_nonneg.mpr
      refine quad_ge_scaled (fun p hp => ?_) hz
      exact (hG.minimum hn).symm.le.trans ((minimumQ_least hn M).2 ⟨p,hp,rfl⟩)
    · rw [add_comm 1,add_comm b]
      exact root_eq hh.le
  refine ⟨_,D.gain_pos,fun Δ hd hd' => ?_⟩
  have ht := translate_le hn (arrows M 1 b) (-r) (c := .dwell Δ) hd
  rw [translate_arrows,← sub_eq_add_neg] at ht
  rw [graph_realize]
  exact (D.lower hn hd hd').trans ht

end OpenLoop
end
