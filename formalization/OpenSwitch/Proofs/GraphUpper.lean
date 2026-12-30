module

public import OpenSwitch.Proofs.GraphLower
public import OpenSwitch.Proofs.SupEstimate
public import OpenSwitch.Proofs.Positive
/-! A contraction certificate valid in every ordering of an independent set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

variable {w : List (Fin m)} {L : Family m d} {τ : ℝ}

def equalHolds (L : Family m d) (w : List (Fin m)) (τ : ℝ) : Word d :=
  w.map fun i => (τ,L i)

theorem equalHolds_legal {c : Timing} (L : Family m d) (w : List (Fin m)) (ht : Duration c τ) :
    Legal L .listed c (equalHolds L w τ) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨ht,i,rfl⟩

theorem equalHolds_elapsed (L : Family m d) (w : List (Fin m)) (τ : ℝ) :
    elapsed (equalHolds L w τ) = w.length * τ := by
  induction w with
  | nil => simp [equalHolds]
  | cons i w ih =>
    change elapsed ((τ,L i) :: equalHolds L w τ) = _
    rw [elapsed_cons,ih,List.length_cons,Nat.cast_succ]
    dsimp
    ring

theorem equalHolds_firstOrder (L : Family m d) (hw : w.Nodup) (hne : 0 < w.length) (τ : ℝ) :
    firstOrder (equalHolds L w τ) =
      (w.length * τ) • mix L (massOn w.toFinset) := by
  have hn : (w.length:ℝ) ≠ 0 := by exact_mod_cast hne.ne'
  rw [firstOrder,equalHolds,List.map_map,← List.sum_toFinset _ hw,mix,Finset.smul_sum]
  conv_rhs => rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ w.toFinset)
    (by intro i _ hi; by_contra hh; simp [massOn,hh] at hi)]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [massOn,ite_eq_left hi,List.toFinset_card_of_nodup hw,smul_smul,Function.comp_apply]
  congr 1
  field_simp

theorem graph_metzler (G : Graph n) (b : ℝ) (i : Fin n) :
    Metzler (arrows (realMat (graphM G)) 1 b i) := by
  intro j k h
  cases j using Fin.lastCases <;> cases k using Fin.lastCases
  · exact (h rfl).elim
  · simp [arrows,arrow,unit]
    split <;> norm_num
  · rw [arrows,arrow,border_tr,mul_unit]
    exact (graph_entry _ _ _).1
  · simp [arrows,arrow,show _ ≠ _ from
      fun he => h (congrArg (Fin.castSucc (n := n)) he)]

theorem graph_sup (G : Graph n) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (i : Fin n) (x : Vec (n+1)) :
    ‖(arrows (realMat (graphM G)) 1 b i).mulVec x‖ ≤ 2 * ‖x‖ := by
  have hx (k) := norm_le_pi_norm x k
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  cases k using Fin.lastCases with
  | last =>
    rw [arrows,arrow_last,unit_dot,front,two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (hx _) ?_)
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos hb]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb').trans (hx _)
  | cast k =>
    rw [arrows,arrow_top,mul_unit,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa using hx k.castSucc
    · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (graph_entry _ _ _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (graph_entry _ _ _).2).trans (hx _)

def arrowVec (x : Vec n) (y : ℝ) : Vec (n+1) := Fin.lastCases y x

@[simp] theorem arrowVec_last (x : Vec n) (y : ℝ) : arrowVec x y (Fin.last n) = y :=
  Fin.lastCases_last

@[simp] theorem arrowVec_cast (x : Vec n) (y : ℝ) (i : Fin n) :
    arrowVec x y i.castSucc = x i := Fin.lastCases_castSucc _

@[simp] theorem arrowVec_front (x : Vec n) (y : ℝ) : front (arrowVec x y) = x :=
  funext fun _ => arrowVec_cast _ _ _


variable {j : ℕ} {G : Graph n} {S : Finset (Fin n)}

theorem graph_certificate (h : Independent G S) (hj : 2 ≤ j) (hs : S.card = j)
    {T : ℝ} (ht : 0 < T) (ht' : 2*T ≤ 1/16)
    (he : (graphB j:ℝ) - 1/(j:ℝ) = 16*T) :
    ∃ v : Vec (n+1), (∀ i, 0 < v i) ∧ ‖v‖ ≤ 5/4 ∧
      ∀ i, (mix (arrows (realMat (graphM G)) 1 (graphB j)) (massOn S)).mulVec v i = -8*T := by
  have hp := mass_simplex (S := S) (by omega)
  let M := realMat (graphM G)
  let p := massOn S
  let x := fun i => M.mulVec p i + 8*T
  have hx (i) : 0 < x i ∧ x i ≤ 5/4 := by
    have hl := graph_coordinate G hp.1 i
    have hl' := (hp.1 i).trans hl.1
    have hu := hl.2.trans_eq hp.2
    dsimp only [x,p,M]
    constructor <;> linarith
  refine ⟨arrowVec x 1,?_,?_,?_⟩
  · intro i; cases i using Fin.lastCases with
    | last => simp
    | cast i => rw [arrowVec_cast]; exact (hx _).1
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i; cases i using Fin.lastCases with
    | last => rw [arrowVec_last,norm_one]; norm_num
    | cast i => rw [arrowVec_cast,Real.norm_eq_abs,abs_of_pos (hx _).1]; exact (hx _).2
  · rw [mix_arrows hp]
    intro i; cases i using Fin.lastCases with
    | last =>
      rw [arrow_last,arrowVec_front,arrowVec_last]
      have hd : p ⬝ᵥ x = quad M p + 8*T := by
        simp only [dotProduct,x,quad,mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
        rw [show (∑ i, p i) = 1 from hp.2,one_mul]
      rw [hd,h.mass,hs]
      linarith
    | cast i =>
      rw [arrow_top,arrowVec_cast,arrowVec_last]
      dsimp [x,M,p]
      ring

theorem graph_good (G : Graph n) (hj : 2 ≤ j) {w : List (Fin n)} (hw : w.Nodup)
    (hl : w.length = j) (h : Independent G w.toFinset) :
    GoodPeriod (realize (graphTable G j)) .listed .free (graphPeriod G j w) := by
  let τ : ℝ := 1 / (16 * (j : ℝ)^2 * ((j : ℝ)-1))
  let T : ℝ := w.length * τ
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : 0 < (j:ℝ) := by linarith
  have hj₁ : 0 < (j:ℝ) - 1 := by linarith
  have hτ : 0 < τ := by unfold τ; positivity
  have ht : 0 < T := mul_pos (by exact_mod_cast (show 0 < w.length by omega)) hτ
  have hT : T = 1/(16*(j:ℝ)*(j-1)) := by
    unfold T τ
    rw [hl]
    field_simp
  have ht' : 2*T ≤ 1/16 := by
    rw [hT,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hj' hj₁.le,hj']
  have he : (graphB j:ℝ) - 1/(j:ℝ) = 16*T := by
    rw [hT,graph_cast]
    field_simp
    ring
  obtain ⟨v,hv,hv',hd⟩ := graph_certificate h hj ((List.toFinset_card_of_nodup hw).trans hl) ht ht' he
  obtain ⟨hb,hb'⟩ := graph_b hj
  let L := arrows (realMat (graphM G)) 1 (graphB j)
  change GoodPeriod _ _ _ (equalHolds (realize (graphTable G j)) w τ)
  rw [graph_realize]
  have hw' := equalHolds_legal L w (τ := τ) (c := .free) ⟨hτ,trivial⟩
  have hel : elapsed (equalHolds L w τ) = T := equalHolds_elapsed _ _ _
  have hpos := ht.trans_eq hel.symm
  apply (hw'.period_iff hpos).mpr
  apply (hw'.endpoint_nn (graph_metzler _ _)).radius_lt hv
  have hc := hw'.sup_contract hpos (by rwa [hel]) hv' (graph_sup G hb hb') (by
    intro i
    rw [equalHolds_firstOrder _ hw (by omega),Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,hel]
    change T * (mix L (massOn w.toFinset)).mulVec v i ≤ _
    rw [hd i]
    exact le_of_eq (by ring))
  simpa using hc

theorem independent_size (G : Graph n) (hj : j ≤ alpha G) :
    ∃ w : List (Fin n), w.Nodup ∧ w.length = j ∧ Independent G w.toFinset := by
  obtain ⟨S,h,hs⟩ := maximum_set G
  obtain ⟨T,ht,he⟩ := Finset.exists_subset_card_eq (hj.trans_eq hs.symm)
  exact ⟨T.toList,T.nodup_toList,by simp [he],by simpa using h.sub ht⟩

end OpenLoop
end
