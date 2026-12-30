module

public import OpenSwitch.Proofs.ConeSeparation
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
Normalize the point of least norm in the closed convex hull of a positive orbit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace ConeProof

variable {K : Set (Vec d)} {L : Family m d} {u : Vec d} {w : Word d} {a : Control}

def orbit (L : Family m d) (u : Vec d) : Set (Vec d) :=
  {y | ∃ w, Legal L .listed .free w ∧ y = (endpoint w).mulVec u}

def body (L : Family m d) (u : Vec d) := closure (convexHull ℝ (orbit L u))

theorem occupied (L : Family m d) (u : Vec d) : u ∈ body L u :=
  subset_closure (subset_convexHull ℝ _ ⟨[],legal_nil,by simp⟩)

theorem body_invariant (hw : Legal L .listed .free w) : Acts (body L u) (endpoint w) := by
  let T := (endpoint w).mulVecLin
  have ho : orbit L u ⊆ T ⁻¹' body L u := by
    rintro _ ⟨v,hv,rfl⟩
    exact subset_closure (subset_convexHull ℝ _ ⟨v++w,legal_append.mpr ⟨hv,hw⟩,by
      rw [endpoint_append,← Matrix.mulVec_mulVec]; rfl⟩)
  have h := (convex_convexHull ℝ (orbit L u)).closure
  exact fun _ hx => closure_minimal (convexHull_min ho (h.linear_preimage T))
    (isClosed_closure.preimage T.continuous_of_finiteDimensional) hx

theorem inner_eq (x y : Vec d) : inner ℝ (euclid d x) (euclid d y) = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  simp [euclid]

theorem dot_sq (x : Vec d) : x ⬝ᵥ x = length₂ x ^ 2 := by
  rw [← inner_eq,real_inner_self_eq_norm_sq,euclid_norm]

theorem nearest (ho : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K) :
    ∃ x ∈ K, ∀ y ∈ K, length₂ x ^ 2 ≤ x ⬝ᵥ y := by
  have h₁ : IsClosed (euclid d '' K) := (euclid d).toHomeomorph.isClosedMap K hc
  have h₂ : Convex ℝ (euclid d '' K) := hv.linear_image (euclid d).toLinearEquiv.toLinearMap
  obtain ⟨x,hx,he⟩ := exists_norm_eq_iInf_of_complete_convex (ho.image (euclid d)) h₁.isComplete h₂ 0
  have hi := (norm_eq_iInf_iff_real_inner_le_zero h₂ hx).mp he
  obtain ⟨x,hx,rfl⟩ := hx
  refine ⟨x,hx,fun y hy => ?_⟩
  have hh := hi _ ⟨y,hy,rfl⟩
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq,euclid_norm,inner_eq] at hh
  linarith

theorem witness_of_body (hn : (0:Vec d) ∉ body L u) : ConeWitness L := by
  obtain ⟨x,hx,hh⟩ := nearest ⟨_,occupied L u⟩ isClosed_closure (convex_convexHull ℝ _).closure
  have he : length₂ x ≠ 0 := fun h => hn ((length_eq_zero.mp h) ▸ hx)
  refine ⟨(length₂ x)⁻¹ • x,?_,?_⟩
  · rw [← euclid_norm,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (length_nonneg _)),
      euclid_norm,inv_mul_cancel₀ he]
  intro w hw
  rw [gain_dot,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← pow_two,inv_pow,← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_ne_zero he),one_mul]
  exact hh _ (body_invariant hw x hx)

theorem preserves_word (hp : Preserves L K) (hw : Legal L .listed .free w) :
    Acts K (endpoint w) := by
  induction w with
  | nil => intro x hx; simpa
  | cons a w ih =>
    obtain ⟨⟨ht,i,hi⟩,hw⟩ := legal_cons.mp hw
    intro x hx
    rw [endpoint_cons,hi,← Matrix.mulVec_mulVec]
    exact ih hw _ (hp i _ ht.1 x hx)

theorem witness [NeZero d] (hm : 0 < m) (hk : ProperCone K) (hp : Preserves L K)
    (h : 0 ≤ optimal L a .free) : ConeWitness L := by
  obtain ⟨u,hu⟩ := hk.2.2.2.2
  obtain ⟨g,hg⟩ := positive_sum hk hu
  have ht : orbit L u ⊆ {x | 1 ≤ g x} := by
    rintro _ ⟨w,hw,rfl⟩
    apply hg _ _ (preserves_word hp hw)
    by_cases he : w=[]
    · rw [he,endpoint_nil,norm_one]
    by_contra! hh
    exact (not_lt.mpr h) ((stable_iff_optimal (c := .free) hm trivial).mp
      ((hw.of_listed a).norm_stable (hw.pos he) hh))
  have hb : body L u ⊆ {x | 1 ≤ g x} := closure_minimal
    (convexHull_min ht (convex_halfSpace_ge g.toLinearMap.isLinear 1))
    (isClosed_le continuous_const g.continuous)
  apply witness_of_body (u := u)
  intro hz
  have hh : 1 ≤ g 0 := hb hz
  norm_num at hh

end ConeProof

end OpenLoop
end
