module

public import OpenSwitch.Proofs.LowCriterion
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
Use compactness and separation to control cone-preserving maps by a positive linear functional.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace ConeProof

variable {K : Set (Vec d)} {B : Mat d} {u : Vec d}

def Acts (K : Set (Vec d)) (B : Mat d) := ∀ x ∈ K, B.mulVec x ∈ K

theorem interior_image (hk : ProperCone K) (hu : u ∈ interior K) (ha : Acts K B)
    (hn : ‖B‖ = 1) : B.mulVec u ≠ 0 := by
  intro hz
  have ht (x : Vec d) : B.mulVec x ∈ K := by
    have hcont : Continuous (fun t : ℝ => u + t • x) := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, u + t • x ∈ K :=
      (hcont.tendsto 0).eventually (show K ∈ 𝓝 (u+(0:ℝ) • x) by
        simpa using mem_interior_iff_mem_nhds.mp hu)
    obtain ⟨s,hs,hx⟩ := (frequently_gt_nhds 0 |>.and_eventually he).exists
    have hh := ha _ hx
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,hz,zero_add] at hh
    have hc := hk.2.2.1 _ hh s⁻¹ (inv_nonneg.mpr hs.le)
    rwa [inv_smul_smul₀ hs.ne'] at hc
  have hh : B = 0 := by
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.zero_mulVec]
    exact hk.2.2.2.1 _ (ht x) (by rw [← Matrix.mulVec_neg]; exact ht _)
  rw [hh,norm_zero] at hn
  exact zero_ne_one hn

abbrev DualPositive (K : Set (Vec d)) :=
  {f : Vec d →L[ℝ] ℝ // ∀ x ∈ K, 0 ≤ f x}

theorem separate (hk : ProperCone K) (hu : u ∈ K) (hn : u ≠ 0) :
    ∃ f : DualPositive K, 1 < f.val u := by
  obtain ⟨f,a,hf,ha⟩ := geometric_hahn_banach_point_closed hk.2.1 hk.1
    (show -u ∉ K from fun h => hn (hk.2.2.2.1 _ hu h))
  have hz : (0 : Vec d) ∈ K := by simpa using hk.2.2.1 _ hu 0 le_rfl
  have h₀ : a < 0 := by simpa using ha _ hz
  rw [map_neg] at hf
  have hp : 0 < f u := by linarith
  have hnn (x : Vec d) (hx : x ∈ K) : 0 ≤ f x := by
    by_contra! h
    have hh := ha _ (hk.2.2.1 _ hx (a / f x) (div_nonneg_of_nonpos h₀.le h.le))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h.ne] at hh
    exact lt_irrefl _ hh
  refine ⟨⟨(2/f u) • f,fun x hx => ?_⟩,?_⟩
  · exact mul_nonneg (by positivity) (hnn x hx)
  · change 1 < (2/f u)*f u; rw [div_mul_cancel₀ _ hp.ne']; norm_num

def normals (K : Set (Vec d)) := {B : Mat d | ‖B‖ = 1 ∧ Acts K B}

theorem normals_compact (hk : ProperCone K) : IsCompact (normals K) := by
  have he : normals K = Metric.sphere 0 1 ∩ ⋂ x ∈ K, (act x) ⁻¹' K := by
    ext A; simp only [normals,Metric.mem_sphere,dist_zero_right,Set.mem_inter_iff,
      Set.mem_ofPred_eq,mem_iInter,mem_preimage]; rfl
  rw [he]
  exact (isCompact_sphere _ _).inter_right (isClosed_biInter fun x _ =>
    hk.1.preimage (act x).continuous)

theorem positive_sum (hk : ProperCone K) (hu : u ∈ interior K) :
    ∃ g : Vec d →L[ℝ] ℝ, ∀ B : Mat d, 1 ≤ ‖B‖ → Acts K B → 1 ≤ g (B.mulVec u) := by
  let U (f : DualPositive K) := {B : Mat d | 1 < f.val (B.mulVec u)}
  have ho (f) : IsOpen (U f) := isOpen_lt continuous_const (f.val.continuous.comp (act u).continuous)
  have cover : normals K ⊆ ⋃ f, U f := by
    rintro B ⟨hn,hb⟩
    obtain ⟨f,hf⟩ := separate hk (hb u (interior_subset hu)) (interior_image hk hu hb hn)
    exact mem_iUnion.mpr ⟨f,hf⟩
  obtain ⟨s,hs⟩ := (normals_compact hk).elim_finite_subcover U ho cover
  let g := ∑ f ∈ s, f.val
  refine ⟨g,?_⟩
  have hb (A : Mat d) (ha : A ∈ normals K) : 1 ≤ g (A.mulVec u) := by
    obtain ⟨f,hf,hh⟩ := mem_iUnion₂.mp (hs ha)
    change 1 < f.val (A.mulVec u) at hh
    simp only [g,sum_apply]
    exact hh.le.trans (Finset.single_le_sum (f := fun i : DualPositive K => i.val (A.mulVec u))
      (fun i _ => i.property _ (ha.2 u (interior_subset hu))) hf)
  intro B hn ha
  have hp := zero_lt_one.trans_le hn
  have ht : ‖B‖⁻¹ • B ∈ normals K := by
    refine ⟨by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne'],?_⟩
    intro x hx; rw [Matrix.smul_mulVec]
    exact hk.2.2.1 _ (ha _ hx) _ (by positivity)
  have hh := hb _ ht
  rw [Matrix.smul_mulVec,map_smul,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ hp,one_mul] at hh
  exact hn.trans hh

end ConeProof

end OpenLoop
end
