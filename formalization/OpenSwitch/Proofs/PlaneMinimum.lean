module

public import OpenSwitch.Proofs.NoTurn
/-! Attainment on the pair segments and the planar minimum formula. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Plane

variable {L : Family m 2} {A B : Mat 2} {x y : Vec 2} {t s : ℝ}

theorem cannot_translate (hn : ¬ CanTurn L) (r : ℝ) : ¬ CanTurn (translate r L) := by
  intro hc
  have he : translate (-r) (translate r L) = L := by ext; simp [translate]
  exact hn (he ▸ can_translate hc (-r))

theorem shift_join (A B : Mat 2) (r t : ℝ) :
    abscissa (join (A + r • 1) (B + r • 1) t) = abscissa (join A B t) + r := by
  have he : join (A+r • 1) (B+r • 1) t = join A B t + r • 1 := by
    ext; simp [join]; ring
  rw [he,abscissa_eq,abscissa_eq]
  have hs (M : Mat 2) : disc (M + r • 1) = disc M := by
    simp [disc,Matrix.trace_fin_two,Matrix.det_fin_two]; ring
  rw [hs,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one]
  norm_num; ring

theorem noTurn_lower (hm : 0 < m) (hn : ¬ CanTurn L) (r : ℝ)
    (hr : ∀ i j, ∀ p ∈ Icc (0:ℝ) 1, r ≤ abscissa (join (L i) (L j) p)) :
    r ≤ optimal L .listed .free := by
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := exists_between h
  have hp : PairsPositive (translate (-s) L) := by
    intro i j p ht
    rw [translate,translate,shift_join]
    linarith [hr i j p ht]
  apply noTurn_unstable hm (cannot_translate hn _) hp
  rw [stable_iff_optimal (c := .free) hm trivial,optimal_translate hm]
  linarith

theorem compact_pairs (L : Family m 2) (hn : ¬ CanTurn L) : IsCompact (planarCandidates L) := by
  have he : planarCandidates L = ⋃ i, ⋃ j,
      (fun t => abscissa (join (L i) (L j) t)) '' Icc (0:ℝ) 1 := by
    ext r
    simp only [planarCandidates,ite_eq_right hn,Set.mem_ofPred_eq,mem_iUnion,mem_image,join]
    simp [eq_comm]
  rw [he]
  refine isCompact_iUnion (fun i => isCompact_iUnion fun j =>
    isCompact_Icc.image (abscissa_continuous.comp ?_))
  unfold join; fun_prop

theorem noTurn_least (hm : 0 < m) (hn : ¬ CanTurn L) : IsLeast (planarCandidates L)
    (optimal L .listed .free) := by
  let : NeZero m := ⟨hm.ne'⟩
  have he : (planarCandidates L).Nonempty := by
    rw [planarCandidates,ite_eq_right hn]
    exact ⟨_,0,0,0,left_mem_Icc.mpr zero_le_one,rfl⟩
  obtain ⟨r,hr⟩ := (compact_pairs L hn).exists_isLeast he
  have hl : r ≤ optimal L .listed .free := noTurn_lower hm hn r (fun i j p hp =>
    hr.2 (by rw [planarCandidates,ite_eq_right hn]; exact ⟨i,j,p,hp,rfl⟩))
  have hu : optimal L .listed .free ≤ r := by
    have hs := hr.1
    rw [planarCandidates,ite_eq_right hn] at hs
    obtain ⟨i,j,p,hp,rfl⟩ := hs
    apply InHull.optimal_le hm
    exact convex_hull L (allowed_index L .hull i) (allowed_index L .hull j)
      (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel _ _)
  rwa [le_antisymm hu hl]

theorem least (hm : 0 < m) (L : Family m 2) (u : Control) :
    IsLeast (planarCandidates L) (optimal L u .free) := by
  rw [free_optimal hm L u .listed]
  by_cases h : CanTurn L
  · exact turn_least hm h
  · exact noTurn_least hm h

end Plane
end OpenLoop
end
