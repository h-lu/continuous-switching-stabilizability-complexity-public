module

public import OpenSwitch.Proofs.SpecialStep

/-!
Separate finitely many rational projective addresses by assigning integral sites.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Letters
variable {D R s x y ξ q : ℚ} {u v : QVec 2} {M : RatMat 2}

def Site (C z : ℚ) : Prop := |z| ≤ C ∧ ∃ i : ℤ, (i:ℚ) = z

theorem Site.sep {C : ℚ} (hx : Site C x) (hy : Site C y) (h : x ≠ y) : 1 ≤ |x-y| := by
  obtain ⟨_,i,rfl⟩ := hx
  obtain ⟨_,j,rfl⟩ := hy
  have hn : i ≠ j := fun he => h (by rw [he])
  have hh : 1 ≤ |i-j| := by rw [le_abs]; omega
  exact_mod_cast hh

variable {E : Type} {C : ℚ} {f g : E → ℚ}
abbrev post (f g : E → ℚ) (e : E) := place (f e) (g e)

def Clear (C : ℚ) (f g : E → ℚ) (a : Finset E) : Prop :=
  (∀ e ∈ a, ∀ i, i ≠ 0 → C+1 ≤ |post f g e i|) ∧
  ∀ e ∈ a, ∀ j ∈ a, ∀ i k, i ≠ 0 → k ≠ 0 → (e ≠ j ∨ i ≠ k) →
    1 ≤ |post f g e i-post f g j k|

theorem finite_bound {I : Type} [Finite I] (f : I → ℚ) :
    ∃ R : ℚ, 0 < R ∧ ∀ i, |f i| < R := by
  obtain ⟨R,hR⟩ := (Set.finite_range (fun i => |f i|)).bddAbove
  exact ⟨max R 0+1,by positivity,fun i => by
    have hr : |f i| ≤ R := hR (Set.mem_range_self i)
    linarith [le_max_left R (0:ℚ)]⟩

theorem clear_partial (C : ℚ) (f : E → ℚ) (a : Finset E) : ∃ g, Clear C f g a := by
  induction a using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [Clear]⟩
  | @insert e a he ih =>
    obtain ⟨g,hl,hs⟩ := ih
    obtain ⟨R,hR,hr⟩ := finite_bound (fun p : (↥a) × Fin 4 => post f g p.1.val p.2)
    let k := max C R + |f e| + 2
    let g' := Function.update g e k
    have hg (u) (hu : u ∈ a) (i) : post f g' u i = post f g u i := by
      have h : u ≠ e := by rintro rfl; contradiction
      simp [post,g',h]
    have hg' (i) : post f g' e i = place (f e) k i := by simp [post,g']
    have hk : |f e|+1 < k := by unfold k; linarith [le_max_right C R]
    have hm (i : Fin 4) (hi : i ≠ 0) : max C R + 1 ≤ |post f g' e i| := by
      rw [hg']
      fin_cases i
      · contradiction
      all_goals
        simp [place]
        unfold k
        rw [le_abs]
        first
        | left; linarith [le_max_right C R,neg_le_abs (f e),abs_nonneg (f e)]
        | right; linarith [le_max_right C R,le_abs_self (f e),abs_nonneg (f e)]
    have hx (i : Fin 4) (hi : i ≠ 0) (u) (hu : u ∈ a) (j) :
        1 ≤ |post f g' e i-post f g' u j| := by
      have ht : |post f g u j| < R := hr (⟨u,hu⟩,j)
      rw [hg u hu]
      linarith [hm i hi,le_max_right C R,
        abs_sub_abs_le_abs_sub (post f g' e i) (post f g u j)]
    refine ⟨g',?_,?_⟩
    · intro u hu i hi
      rcases Finset.mem_insert.mp hu with rfl|ha
      · exact le_trans (add_le_add_left (le_max_left _ _) _) (hm _ hi)
      · rw [hg u ha]
        exact hl u ha i hi
    · intro u hu v hv i j hi hj hn
      rcases Finset.mem_insert.mp hu with eu|hu' <;>
        rcases Finset.mem_insert.mp hv with ev|hv'
      · subst u; subst v
        rw [hg',hg']
        have hne := hn.resolve_left (not_not.mpr rfl)
        have hk' : 1 < k := by linarith [abs_nonneg (f e)]
        fin_cases i <;> fin_cases j <;> simp [place] at hi hj hne ⊢ <;> rw [le_abs] <;>
          first | left; linarith | right; linarith
      · subst u; exact hx i hi _ hv' _
      · subst v; rw [abs_sub_comm]; exact hx j hj _ hu' _
      · rw [hg _ hu',hg _ hv']
        exact hs _ hu' _ hv' _ _ hi hj hn

structure Addresses (C R : ℚ) (f g : E → ℚ) : Prop where
  size : 20 ≤ C
  outside : 2*C+4 < R
  bound : ∀ e i, 2*|post f g e i| < R
  site : ∀ e, Site C (f e)
  distant : ∀ e i, i ≠ 0 → C+1 ≤ |post f g e i|
  unique : ∀ e j i k, i ≠ 0 → k ≠ 0 → (e ≠ j ∨ i ≠ k) →
    1 ≤ |post f g e i-post f g j k|

theorem addresses [Finite E] (hC : 20 ≤ C) (h : ∀ e, Site C (f e)) :
    ∃ R g, Addresses C R f g := by
  let := Fintype.ofFinite E
  obtain ⟨g,hl,hs⟩ := clear_partial C f Finset.univ
  obtain ⟨R,hR,hr⟩ := finite_bound (fun p : E × Fin 4 => post f g p.1 p.2)
  refine ⟨2*C+5+2*R,g,hC,by linarith,?_,h,
    fun e i => hl e (Finset.mem_univ e) i,
    fun e j i k => hs e (Finset.mem_univ e) j (Finset.mem_univ j) i k⟩
  intro e i
  have ht : |post f g e i| < R := hr (e,i)
  linarith

theorem Addresses.radius (h : Addresses C R f g) : 4 < R := by
  linarith [h.size,h.outside]

theorem Addresses.inside (h : Addresses C R f g) (hs : Site C s) : 2*|s| < R := by
  linarith [h.outside,hs.1]

theorem Addresses.far_mid (h : Addresses C R f g) (hs : Site C s) (e : E) {i : Fin 4}
    (hi : i ≠ 0) : 1 ≤ |post f g e i-s| := by
  linarith [h.distant e i hi,hs.1,abs_sub_abs_le_abs_sub (post f g e i) s]

end Letters
end OpenLoop
end
