module

public import OpenSwitch.Proofs.TurnGrowth
public import Mathlib.Analysis.Convex.PartitionOfUnity
/-! Separating finitely many planar velocities from the negative quadrant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Plane

variable {L : Family m 2} {A B : Mat 2} {x y : Vec 2} {t s : ℝ}

def join (A B : Mat 2) (p : ℝ) := (1-p) • A + p • B

def PairsPositive (L : Family m 2) : Prop :=
  ∀ i j, ∀ p ∈ Icc (0:ℝ) 1, 0 < abscissa (join (L i) (L j) p)

def blend (a b t : ℝ) := (1-t)*a+t*b

theorem separate (a b : Vec m)
    (h : ∀ i j, ∀ p ∈ Icc (0:ℝ) 1, 0 < blend (a i) (a j) p ∨ 0 < blend (b i) (b j) p) :
    ∃ t ∈ Icc (0:ℝ) 1, ∀ i, 0 < blend (a i) (b i) t := by
  have hpos (i) : 0 < a i ∨ 0 < b i := by
    simpa [blend] using h i i 0 (left_mem_Icc.mpr zero_le_one)
  let S := Finset.univ.filter (fun i => a i ≤ 0)
  by_cases hs : S.Nonempty
  · let r (i) := -a i / (b i - a i)
    obtain ⟨i,hi,hr⟩ := S.exists_max_image r hs
    have ha := (Finset.mem_filter.mp hi).2
    have hb := (hpos i).resolve_left (not_lt.mpr ha)
    have hba := sub_pos.mpr (ha.trans_lt hb)
    have hl : 0 ≤ r i := div_nonneg (neg_nonneg.mpr ha) hba.le
    have hu : r i < 1 := (div_lt_one hba).mpr (by linarith)
    have he (j) : ∀ᶠ t in 𝓝[>] (r i), 0 < blend (a j) (b j) t := by
      by_cases hj : a j ≤ 0
      · have hb' := (hpos j).resolve_left (not_lt.mpr hj)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hr' := (hr j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)).trans_lt
          (show r i < t from ht)
        have h' := (div_lt_iff₀ (sub_pos.mpr (hj.trans_lt hb'))).mp hr'
        unfold blend; linarith
      · have ha' := lt_of_not_ge hj
        have hg : 0 < blend (a j) (b j) (r i) := by
          have hden := sub_pos.mpr (ha.trans_lt ha')
          let p := -a i / (a j - a i)
          have hp : p ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) hden.le,
            (div_le_one hden).mpr (by linarith)⟩
          have hzero : blend (a i) (a j) p = 0 := by
            unfold blend p; field_simp; ring
          have hh := (h i j p hp).resolve_left (not_lt.mpr hzero.le)
          unfold blend p at hh
          unfold blend r
          field_simp at hh ⊢
          linarith
        have hc : Continuous (blend (a j) (b j)) := by unfold blend; fun_prop
        exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt (lt_mem_nhds hg))
    obtain ⟨t,hgt,hlt,ht⟩ := ((show ∀ᶠ t in 𝓝[>] (r i), r i < t from self_mem_nhdsWithin).and
      ((show ∀ᶠ t in 𝓝[>] (r i), t < 1 from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)).and
        (eventually_all.mpr he))).exists
    exact ⟨t,⟨hl.trans hgt.le,hlt.le⟩,ht⟩
  · refine ⟨0,left_mem_Icc.mpr zero_le_one,fun i => ?_⟩
    have h' : 0 < a i := lt_of_not_ge fun hh =>
      hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩
    simpa [blend] using h'

theorem separate_cont (a b : ℝ → Vec m) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ q i j, ∀ p ∈ Icc (0:ℝ) 1, 0 < blend (a q i) (a q j) p ∨
      0 < blend (b q i) (b q j) p) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ q, f q ∈ Icc (0:ℝ) 1 ∧
       ∀ i, 0 < blend (a q i) (b q i) (f q) := by
  let S (q : ℝ) := {t | t ∈ Icc (0:ℝ) 1 ∧ ∀ i, 0 < blend (a q i) (b q i) t}
  have hc (q) : Convex ℝ (S q) := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ s t hs ht hst
    refine ⟨convex_Icc _ _ hx hy hs ht hst,fun i => ?_⟩
    have he : blend (a q i) (b q i) (s • x + t • y) =
        s * blend (a q i) (b q i) x + t * blend (a q i) (b q i) y := by
      simp only [smul_eq_mul,blend]
      linear_combination -a q i * hst
    rw [he]
    rcases hs.eq_or_lt with h0|hp
    · simp [← h0,show t = 1 by linarith,hy' i]
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (hx' i)) (mul_nonneg ht (hy' i).le)
  have hl (q) : ∃ t, ∀ᶠ r in 𝓝 q, t ∈ S r := by
    obtain ⟨t,ht,he⟩ := separate (a q) (b q) (h q)
    refine ⟨t,Eventually.and (.of_forall fun _ => ht) (eventually_all.mpr fun i => ?_)⟩
    have hc' : Continuous (fun r => blend (a r i) (b r i) t) := by unfold blend; fun_prop
    exact hc'.continuousAt (lt_mem_nhds (he i))
  obtain ⟨f,hf⟩ := exists_continuous_forall_mem_convex_of_local_const hc hl
  exact ⟨f,f.continuous,hf⟩

end Plane
end OpenLoop
end
