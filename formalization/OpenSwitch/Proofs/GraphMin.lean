module

public import OpenSwitch.Proofs.Comparison
/-! Evaluation of the quadratic minimum by moving mass along edges. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {G : Graph n} {p : Vec n} {S : Finset (Fin n)} {i j : Fin n}

theorem Independent.le_alpha (h : Independent G S) : S.card ≤ alpha G :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem alpha_pos (G : Graph n) (hn : 0 < n) : 0 < alpha G := by
  let i : Fin n := ⟨0,hn⟩
  have h : Independent G {i} := by
    intro k hk l hl hkl
    simp only [Finset.mem_singleton] at hk hl
    exact (hkl (hk.trans hl.symm)).elim
  exact lt_of_lt_of_le (by simp) h.le_alpha

theorem maximum_set (G : Graph n) : ∃ S, Independent G S ∧ S.card = alpha G := by
  have hs : Independent G ∅ := by simp [Independent]
  obtain ⟨S,hS,h⟩ := (Finset.univ.filter (Independent G)).exists_mem_eq_sup
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩ Finset.card
  exact ⟨S,(Finset.mem_filter.mp hS).2,h.symm⟩

theorem Independent.sub {T : Finset (Fin n)} (h : Independent G S) (ht : T ⊆ S) :
    Independent G T := fun i hi j hj => h i (ht hi) j (ht hj)

theorem real_graphM (G : Graph n) (i j : Fin n) :
    realMat (graphM G) i j = if i = j ∨ G i j = true then 1 else 0 := by
  by_cases h : i = j ∨ G i j = true <;> simp [realMat,graphM,h]

@[simp] theorem graph_diag (G : Graph n) (i : Fin n) : realMat (graphM G) i i = 1 := by
  simp [real_graphM]

theorem Simple.sym (h : Simple G) : Symmetric (realMat (graphM G)) := by
  intro i j
  simp only [real_graphM,h.2 i j,eq_comm (a := i)]

theorem graph_entry (G : Graph n) (i j : Fin n) :
    realMat (graphM G) i j ∈ Icc (0:ℝ) 1 := by
  rw [real_graphM]; split <;> simp

theorem graph_coordinate (G : Graph n) (hp : ∀ i, 0 ≤ p i) (i : Fin n) :
    p i ≤ (realMat (graphM G)).mulVec p i ∧ (realMat (graphM G)).mulVec p i ≤ ∑ j, p j := by
  unfold Matrix.mulVec dotProduct
  constructor
  · simpa using Finset.single_le_sum
      (s := Finset.univ) (f := fun j => realMat (graphM G) i j * p j)
      (fun j _ => mul_nonneg (graph_entry G i j).1 (hp j)) (Finset.mem_univ i)
  · exact Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_left (hp _) (graph_entry G i j).2

theorem graph_square (G : Graph n) (hp : ∀ i, 0 ≤ p i) (hs : ∀ i ∉ S, p i = 0) :
    (∑ i, p i)^2 ≤ (S.card : ℝ) * quad (realMat (graphM G)) p := by
  have h : (∑ i ∈ S, p i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, p i ^ 2 := by
    simpa using S.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) p
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hs i hi)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [hs i hi])]
  exact Finset.sum_le_sum fun i _ => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (graph_coordinate G hp i).1 (hp i)

theorem unit_dot (i : Fin n) (p : Vec n) : unit i ⬝ᵥ p = p i := by simp [dotProduct,unit]

theorem Symmetric.quad_move {M : Mat n} (hM : Symmetric M) (p v : Vec n) (c : ℝ) :
    quad M (p + c • v) = quad M p + 2*c*(v ⬝ᵥ M.mulVec p) + c^2*quad M v := by
  change (p + c • v) ⬝ᵥ M.mulVec (p + c • v) = p ⬝ᵥ M.mulVec p +
    2*c*(v ⬝ᵥ M.mulVec p) + c^2*(v ⬝ᵥ M.mulVec v)
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,smul_dotProduct,
    dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,hM.swap_dot p v]
  simp only [smul_eq_mul]
  ring


theorem Simple.merge (hG : Simple G) (_hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (he : G i j = true) (hp : Simplex p) (hs : ∀ k ∉ S, p k = 0)
    (hd : (realMat (graphM G)).mulVec p j ≤ (realMat (graphM G)).mulVec p i) :
    ∃ u, Simplex u ∧ (∀ k ∉ S.erase i, u k = 0) ∧
      quad (realMat (graphM G)) u ≤ quad (realMat (graphM G)) p := by
  let v : Vec n := unit j - unit i
  have hv : ∑ k, v k = 0 := by simp [v,Finset.sum_sub_distrib,unit]
  refine ⟨p + p i • v,⟨?_,?_⟩,?_,?_⟩
  · intro k
    by_cases h : k = i
    · subst k; simp [v,unit,hne.symm]
    · simp only [Pi.add_apply,Pi.smul_apply,v,Pi.sub_apply,smul_eq_mul]
      refine add_nonneg (hp.1 _) (mul_nonneg (hp.1 _) ?_)
      simp [unit,Ne.symm h]; split <;> norm_num
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,hv,hp.2,mul_zero,add_zero]
  · intro k hk
    by_cases h : k = i
    · subst k; simp [v,unit,hne.symm]
    · have hk' : k ∉ S := fun H => hk (Finset.mem_erase.mpr ⟨h,H⟩)
      have h' : k ≠ j := fun H => hk' (H.symm ▸ hj)
      simp [v,unit,Ne.symm h,h'.symm,hs k hk']
  · have hvq : quad (realMat (graphM G)) v = 0 := by
      change v ⬝ᵥ (realMat (graphM G)).mulVec v = 0
      rw [show v = unit j - unit i from rfl,Matrix.mulVec_sub,sub_dotProduct,unit_dot,unit_dot]
      simp [mul_unit,real_graphM,he,← hG.2 i j]
    rw [hG.sym.quad_move,hvq,mul_zero,add_zero]
    unfold v
    rw [sub_dotProduct,unit_dot,unit_dot]
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hp.1 _)) (sub_nonpos.mpr hd))

theorem Simple.motzkin (hG : Simple G) (hp : Simplex p) (hs : ∀ k ∉ S, p k = 0) :
    1 ≤ (alpha G : ℝ) * quad (realMat (graphM G)) p := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    by_cases h : Independent G S
    · have hq : 0 ≤ quad (realMat (graphM G)) p := Finset.sum_nonneg fun i _ =>
        mul_nonneg (hp.1 i) ((hp.1 i).trans (graph_coordinate G hp.1 i).1)
      have hl := graph_square G hp.1 hs
      rw [hp.2,one_pow] at hl
      exact hl.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le_alpha) hq)
    · unfold Independent at h
      push Not at h
      obtain ⟨i,hi,j,hj,hne,he⟩ := h
      have step {u : Vec n} {k} (hk : k ∈ S) (hu : Simplex u)
          (hsu : ∀ l ∉ S.erase k, u l = 0)
          (hqu : quad (realMat (graphM G)) u ≤ quad (realMat (graphM G)) p) :=
        (ih _ (Finset.erase_ssubset hk) hu hsu).trans (mul_le_mul_of_nonneg_left hqu
          (Nat.cast_nonneg (alpha G)))
      rcases le_total ((realMat (graphM G)).mulVec p j)
          ((realMat (graphM G)).mulVec p i) with h|h
      · obtain ⟨u,hu,hsu,hqu⟩ := hG.merge hi hj hne (by simpa using he) hp hs h
        exact step hi hu hsu hqu
      · obtain ⟨u,hu,hsu,hqu⟩ := hG.merge hj hi hne.symm (by simpa [hG.2 j i] using he) hp hs h
        exact step hj hu hsu hqu


theorem mass_simplex (hs : 0 < S.card) : Simplex (massOn S) := by
  have hk : (0:ℝ) < S.card := by exact_mod_cast hs
  constructor
  · intro i; unfold massOn; split <;> positivity
  · simp [massOn,hk.ne']

theorem Independent.coordinate (h : Independent G S) (hi : i ∈ S)
    (hs : ∀ k ∉ S, p k = 0) : (realMat (graphM G)).mulVec p i = p i := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hji
    by_cases hj : j ∈ S
    · simp [real_graphM,Ne.symm hji,h i hi j hj (Ne.symm hji)]
    · rw [hs j hj,mul_zero]

theorem Independent.mass (h : Independent G S) :
    quad (realMat (graphM G)) (massOn S) = 1 / (S.card : ℝ) := by
  unfold quad
  by_cases hs : 0 < S.card
  · have hm := (mass_simplex hs).2
    calc
      _ = ∑ i, massOn S i * (1/(S.card:ℝ)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi : i ∈ S
        · rw [h.coordinate hi (p := massOn S) (by intro j hj; simp [massOn,hj])]
          simp [massOn,hi]
        · simp [massOn,hi]
      _ = _ := by rw [← Finset.sum_mul,hm,one_mul]
  · have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hs)
    simp [he,massOn]

theorem Simple.minimum (hG : Simple G) (hn : 0 < n) :
    minimumQ (realMat (graphM G)) = 1 / (alpha G : ℝ) := by
  obtain ⟨S,hS,hs⟩ := maximum_set G
  have ha := alpha_pos G hn
  have hm := minimumQ_least hn (realMat (graphM G))
  obtain ⟨p,hp,he⟩ := hm.1
  refine le_antisymm (hm.2 ⟨massOn S,mass_simplex (hs.symm ▸ ha),by rw [hS.mass,hs]⟩) ?_
  rw [he,div_le_iff₀ (by exact_mod_cast ha : (0:ℝ) < alpha G),mul_comm]
  exact hG.motzkin (S := Finset.univ) hp (by simp)

theorem Independent.minimizer (h : Independent G S) (hs : S.card = alpha G) (hG : Simple G)
    (hn : 0 < n) : Minimizer (realMat (graphM G)) (massOn S) :=
  ⟨mass_simplex (by rw [hs]; exact alpha_pos G hn),by rw [h.mass,hs,hG.minimum hn]⟩

end OpenLoop
end
