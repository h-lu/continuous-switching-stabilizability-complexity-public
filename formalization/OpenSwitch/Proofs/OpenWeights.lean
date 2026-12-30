module

public import OpenSwitch.Proofs.StaticOpen

/-!
Use openness and positive scaling to move the simplex problem to the open unit cube.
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


theorem scale_hurwitz {A : Mat d} {a : ℝ} (ha : 0 < a) (h : Hurwitz A) :
    Hurwitz (a • A) := by
  intro z hz
  obtain ⟨x,hx,he⟩ := eig_iff.mp hz
  rw [complexify_smul,Matrix.smul_mulVec] at he
  have hc : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hg : (a:ℂ)⁻¹ * z ∈ eig A := by
    rw [eig_iff]
    exact ⟨x,hx,by rw [mul_smul,← he,inv_smul_smul₀ hc]⟩
  have hl := h _ hg
  rw [← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hl
  exact neg_of_mul_neg_right hl (inv_pos.mpr ha).le

theorem mix_scale (L : Family m d) (p : Vec m) (a : ℝ) :
    mix L (a • p) = a • mix L p := by
  simp only [mix,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul]

theorem weights_iff (hm : 0 < m) (L : Family m d) :
    Static L ↔ (stableSet L).Nonempty := by
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,he⟩
    let u := fun t : ℝ => fun i => (p i + t)/2
    have h0 : u 0 = (1/2:ℝ) • p := by ext i; simp [u]; ring
    have hc : Continuous u := by unfold u; fun_prop
    have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Hurwitz (mix L (u t)) := by
      have hv : Hurwitz (mix L (u 0)) := by
        rw [h0,mix_scale]
        exact scale_hurwitz (by norm_num) he
      exact ((open_stable L).preimage hc).eventually_mem hv |>.filter_mono nhdsWithin_le_nhds
    have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
      (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,h1,hh⟩ := (eventually_mem_nhdsWithin.and (hb.and hs)).exists
    refine ⟨u t,fun i => ?_,hh⟩
    have hj := (Finset.single_le_sum (f:=p) (fun i _ => hp.1 i) (Finset.mem_univ i)).trans_eq hp.2
    change 0 < t at ht
    unfold u; constructor <;> linarith [hp.1 i]
  · rintro ⟨p,hp,he⟩
    let _ : NeZero m := ⟨hm.ne'⟩
    have hs : 0 < ∑ i, p i :=
      Finset.sum_pos (fun i _ => (hp i).1) Finset.univ_nonempty
    let a := (∑ i, p i)⁻¹
    have ha : 0 < a := inv_pos.mpr hs
    refine ⟨_,⟨a • p,⟨fun i => mul_nonneg ha.le (hp i).1.le,?_⟩,rfl⟩,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      exact inv_mul_cancel₀ hs.ne'
    · rw [mix_scale]
      exact scale_hurwitz ha he

end Decision
end OpenLoop
end
