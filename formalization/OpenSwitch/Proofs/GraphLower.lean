module

public import OpenSwitch.Proofs.GraphRate

/-! A repeated word using fewer than j vertices cannot stabilize. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {w : Word d} {s t : ℝ} {A : Signal d} {L : Family m d} {c : Timing}

theorem Plays.cover (hp : Plays A s w) (ht : t ∈ Ico s (s+elapsed w)) :
    ∃ a ∈ w, A t = a.2 := by
  induction w generalizing s with
  | nil => simp at ht
  | cons a w ih =>
    by_cases h : t < s+a.1
    · exact ⟨a,List.mem_cons_self,hp.on_head t ⟨ht.1,h⟩⟩
    · obtain ⟨b,hb,he⟩ := ih (plays_cons.mp hp).2
        ⟨le_of_not_gt h,by simpa [add_assoc] using ht.2⟩
      exact ⟨b,List.mem_cons_of_mem _ hb,he⟩

theorem Repeats.support (hr : Repeats w A) (hw : Legal L .listed c w) :
    ∃ S : Finset (Fin m), S.card ≤ w.length ∧
      ∀ r, 0 ≤ r → ∃ i ∈ S, A r = L i := by
  have h (k : Fin w.length) : ∃ i, (w.get k).2 = L i := (hw _ (w.get_mem k)).2
  choose f hf using h
  refine ⟨Finset.univ.image f,Finset.card_image_le.trans (Finset.card_fin _).le,?_⟩
  intro r hr'
  obtain ⟨k,hk⟩ := cut_cover (a := fun k => k * elapsed w) (by simp)
    (tendsto_natCast_atTop_atTop.atTop_mul_const hr.1) hr'
  rw [Nat.cast_succ,add_mul,one_mul] at hk
  obtain ⟨a,ha,he⟩ := (hr.2 k).cover hk
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  exact ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ _),he.trans (hf i)⟩

theorem ArrowPath.zero_outside {M : Mat n} {a b : ℝ} {q z : ℝ → Vec n} {y : ℝ → ℝ}
    (h : ArrowPath M a b q z y 0 t) (ht : 0 ≤ t) (hz : z 0 = 0) {i : Fin n}
    (hq : ∀ r, 0 ≤ r → q r i = 0) : z t i = 0 := by
  have he := (h.zline i).exact_growth ht (-a) (by
    intro r hr
    simp [zRhs,hq r hr.1])
  simpa [hz] using he

theorem graph_support_bound {G : Graph n} {S : Finset (Fin n)} {j : ℕ}
    (hj : 2 ≤ j) (hs : S.card < j) {p : Vec n} (hp : ∀ i, 0 ≤ p i)
    (hz : ∀ i ∉ S, p i = 0) :
    (graphB j : ℝ) * (∑ i, p i)^2 ≤ quad (realMat (graphM G)) p := by
  have ht : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hcard : (S.card:ℝ) ≤ j - (1:ℝ) := by
    rw [le_sub_iff_add_le]; exact_mod_cast hs
  have hq : 0 ≤ quad (realMat (graphM G)) p := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp i) ((hp i).trans (graph_coordinate G hp i).1)
  rw [graph_cast,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by linarith : 0 < (j:ℝ)-1),mul_comm]
  exact (graph_square G hp hz).trans (mul_le_mul_of_nonneg_right hcard hq)

theorem graph_min_pieces {G : Graph n} {j k : ℕ} (hG : Simple G) (hj : 2 ≤ j)
    (h : Pieces (realize (graphTable G j)) .listed .free k) : j ≤ k := by
  rw [graph_realize] at h
  obtain ⟨w,⟨hw,A,ha,hr,he⟩,hk⟩ := h
  obtain ⟨S,hs,h⟩ := hr.support hw
  by_contra! hkj
  have hS := hs.trans_lt (hk.trans_lt hkj)
  let b : ℝ := graphB j
  obtain ⟨hb,hb'⟩ := graph_b hj
  let N : Mat 1 := Matrix.of fun _ _ => b
  have hN : Symmetric N := fun _ _ => rfl
  let p : Vec 1 := unit 0
  have hp : quad N p = b := by simp [quad,N,p,unit,Matrix.mulVec,dotProduct]
  obtain ⟨u,v,hu,hv,H⟩ := const_path hN 1 b (Simplex.unit 0)
  obtain ⟨x,hx,hx₀⟩ := he.1 (unit (Fin.last n))
  obtain ⟨K,hK⟩ := ha.hasBound
  let q (r : ℝ) : Vec n := if hr : 0 ≤ r then unit (h r hr).choose else 0
  have hq (r : ℝ) (hr : 0 ≤ r) : Simplex (q r) ∧ A r = arrow (realMat (graphM G)) 1 b (q r) := by
    rw [show q r = unit (h r hr).choose by simp [q,hr]]
    exact ⟨Simplex.unit _,(h r hr).choose_spec.2⟩
  obtain ⟨z,hz,hz'⟩ := lift_unit hG.sym hK hq hx hx₀
  have hzero (i : Fin n) (hi : i ∉ S) (r : ℝ) (hr : 0 ≤ r) : q r i = 0 := by
    have hn : (h r hr).choose ≠ i := fun he => hi (he ▸ (h r hr).choose_spec.1)
    simp [q,hr,unit,hn]
  have hl : Tendsto (fun t => x t (Fin.last n)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mp (he.attractive.2 x hx) _
  have hf : (1:ℝ)/2 ≤ 0 := by
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hc := (hz' t ht).compare (H t ht).1 ht hG.sym hN hb' hz
      (by simp [hx₀,unit]) hu hv (hp.symm ▸ hb.le) (by
        intro r hrt hzr
        rw [hp]
        exact graph_support_bound (G := G) hj hS hzr (fun i hi =>
          (hz' r hrt.1).zero_outside hrt.1 hz (hzero i hi)))
    refine le_trans ?_ hc.2
    have hlow := (H t ht).1.lower_exp ht hN hb' hu hv (hp.symm ▸ hb.le)
    have hroot : root 1 b (quad N p) = 0 := by rw [hp]; simpa [b] using root_boundary hb' hb
    rw [hroot,zero_mul,Real.exp_zero] at hlow
    linarith
  norm_num at hf

end OpenLoop
end
