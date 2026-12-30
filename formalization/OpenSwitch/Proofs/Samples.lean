module

public import OpenSwitch.Proofs.QueueBound

/-!
Find a rational test point near the left boundary of a successful vertical interval.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Decision
open Timed


def sample (j : ℕ) (x : ℚ) := x + 2 * mesh j
def trials (b a : ℕ) (f : ℝ → ℝ) :=
  let j := resolution b a f
  (queue b f j).map (sample j)
def descend (b a k : ℕ) (F : Vec (n+1) → ℝ) (V : Set (Vec (n+1))) :=
  {y ∈ domainOf (project b a k F) |
    ∃ t ∈ trials b a (fiber F y), liftPoint t y ∈ V}

variable {F : Vec (n+1) → ℝ} {V : Set (Vec (n+1))} {a k : ℕ} {y : Vec n}
theorem Line.continuous {f : ℝ → ℝ} (h : Line d f) : Continuous f := by
  obtain ⟨p,_,he⟩ := h
  rw [← show (fun t => p.eval t) = f from funext he]; exact p.continuous

theorem left_wall {f : ℝ → ℝ} (hc : Continuous f) (h0 : f 0 = 0)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (he : f t ≠ 0) :
    ∃ z ∈ Icc (0:ℝ) 1, f z = 0 ∧ z < t ∧ ∀ u, z < u → u ≤ t → f u ≠ 0 := by
  let S := Icc (0:ℝ) t ∩ {u | f u = 0}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨z,⟨⟨hz₁,hz₂⟩,hz⟩,hm⟩ := hs.exists_isGreatest ⟨0,⟨le_rfl,ht.1.le⟩,h0⟩
  exact ⟨z,⟨hz₁,hz₂.trans ht.2.le⟩,hz,hz₂.lt_of_ne fun e => he (e ▸ hz),
    fun u h₁ h₂ hu => h₁.not_ge (hm ⟨⟨hz₁.trans h₁.le,h₂⟩,hu⟩)⟩

theorem Good.trial (h : Good (d+2) a k F) (hf : Regular d F) (hv : Region F V)
    (hy : project (d+2) a k F y ≠ 0) (he : y ∈ above V) :
    ∃ t ∈ trials (d+2) a (fiber F y), liftPoint t y ∈ V := by
  obtain ⟨t,ht⟩ := he
  have hl := hf.fiberLine y
  have hn := fiber_ne (hv.2.1 ht)
  obtain ⟨z,hz,hz',hzt,hw⟩ := left_wall hl.continuous (fiber_zero F y) (hv.inside ht).1 hn
  let j := resolution (d+2) a (fiber F y)
  obtain ⟨x,hx,hzx⟩ := queue_cover hl ⟨t,hn⟩ hz hz' j
  let v : ℝ := sample j x
  refine ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
  change liftPoint v y ∈ V
  have hp : 0 < (mesh j:ℝ) := by exact_mod_cast mesh_pos j
  have hv' : v = (x:ℝ)+2*(mesh j:ℝ) := by simp [v,sample]
  have hzv : z < v := by linarith [hzx.2]
  apply hv.slide isPreconnected_uIcc (left_mem_uIcc (a:=t) (b:=v)) ht _ v right_mem_uIcc
  intro u hu
  have hzu : z < u := (lt_min hzt hzv).trans_le hu.1
  rcases le_or_gt u t with hut|hut
  · exact hw u hzu hut
  · have huv : u ≤ v := (le_max_iff.mp hu.2).resolve_left hut.not_ge
    have hd : |u-z| < 3*(mesh j:ℝ) := by rw [abs_of_pos (sub_pos.mpr hzu)]; linarith [hzx.1]
    exact fun hu' => hzu.ne' (h.resolved y hy z u hz' hu' hd)

theorem Good.descend_eq (h : Good (d+2) a k F) (hf : Regular d F) (hv : Region F V) :
    descend (d+2) a k F V = domainOf (project (d+2) a k F) ∩ above V := by
  ext y
  exact ⟨fun ⟨hy,t,_,ht⟩ => ⟨hy,t,ht⟩,fun ⟨hy,he⟩ => ⟨hy,h.trial hf hv hy.2 he⟩⟩

end Decision
end OpenLoop
end
