module

public import OpenSwitch.Proofs.ProjectionFlow

/-!
Pass gain lower bounds through the exponential series to rule out a stabilizing constant
mixture.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Hold

variable {u f : Vec d} {t r : ℝ} {P : Mat d} {L : Family m d}

theorem gain_sum {ι : Type} (s : Finset ι) (A : ι → Mat d) (u f : Vec d) :
    gain f (∑ i ∈ s, A i) u = ∑ i ∈ s, gain f (A i) u := by
  simp only [gain,Matrix.sum_mulVec,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem gain_smul (x : ℝ) (A : Mat d) (u f : Vec d) :
    gain f (x • A) u = x * gain f A u := by
  rw [gain_dot,gain_dot,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem exp_gain (h : ∀ k : ℕ, r ≤ gain f (P^k) u) (ht : 0 ≤ t) :
    Real.exp t * r ≤ gain f (flow P t) u := by
  have h₁ := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t
  have h₂ := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • P)
  rw [Real.exp_eq_exp_ℝ]
  apply le_of_tendsto_of_tendsto' (Tendsto.mul_const r h₁)
    (((continuous_gain f u).tendsto _).comp h₂)
  intro s
  simp only [Function.comp_apply,Finset.sum_mul,gain_sum,smul_pow,gain_smul,smul_eq_mul,mul_assoc]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h k) (pow_nonneg ht k)) (by positivity)

theorem damp_gain (h : ∀ k : ℕ, r ≤ gain f (P^k) u) (ht : 0 ≤ t) :
    r ≤ gain f (flow (P-1) t) u := by
  rw [show P-1 = P+(-1:ℝ) • 1 by simp [sub_eq_add_neg],flow_translate,gain_smul,neg_one_mul,
    Real.exp_neg,← div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact exp_gain h ht

theorem mix_damp {p : Vec m} (hp : Simplex p) (L : Family m d) :
    mix (damp L) p = mix L p - 1 := by
  simp only [mix,damp,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hp.2,one_smul]

theorem split_last (hm : 0 < m) {p : Vec (m+1)} (hp : Simplex p)
    (L : Family m d) (R : Mat d) :
    ∃ q : Vec m, Simplex q ∧ InHull (appendMode (fun _ : Fin 1 => mix L q) R)
      (mix (appendMode L R) p) := by
  let a := ∑ i : Fin m, p i.castSucc
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => hp.1 _
  have hb : a + p (Fin.last m) = 1 := by simpa only [Fin.sum_univ_castSucc] using hp.2
  have hh : ∃ q : Vec m, Simplex q ∧ ∀ i : Fin m, p i.castSucc = a*q i := by
    by_cases hx : a = 0
    · refine ⟨unit ⟨0,hm⟩,Simplex.unit _,fun i => ?_⟩
      rw [hx,zero_mul]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp.1 j.castSucc)).mp hx i (Finset.mem_univ i)
    refine ⟨fun i => p i.castSucc / a,⟨fun _ => div_nonneg (hp.1 _) ha,?_⟩,?_⟩
    · rw [← Finset.sum_div]; exact div_self hx
    · intro i; exact (mul_div_cancel₀ _ hx).symm
  obtain ⟨q,hq,h⟩ := hh
  refine ⟨q,hq,![a,p (Fin.last m)],⟨?_,?_⟩,?_⟩
  · intro i; fin_cases i
    · exact ha
    · exact hp.1 _
  · simpa [Fin.sum_univ_two] using hb
  · rw [mix,Fin.sum_univ_castSucc,mix,Fin.sum_univ_castSucc]
    simp [h,mix,Finset.smul_sum,smul_smul]
    exact congrArg (p (Fin.last m) • ·) (append_last _ _).symm

theorem no_static [NeZero d] (hm : 0 < m) (h : gain f 1 u = 1)
    (hg : ∀ p, Simplex p → ∀ t, 0 ≤ t → 1 ≤ gain f (flow (mix L p) t) u) :
    ¬ Static (appendMode L (back 1 u f)) := by
  rintro ⟨B,⟨p,hp,rfl⟩,hH⟩
  obtain ⟨q,hq,hb⟩ := split_last hm hp L (back 1 u f)
  have hs := Static.stable_free (Nat.succ_pos _) ⟨_,hb,hH⟩ .hull
  refine return_obstructs h zero_lt_one ?_ hs
  intro w hw
  have he : endpoint w = flow (mix L q) (elapsed w) := by
    clear hs
    induction w with
    | nil => simp
    | cons a w ih =>
      obtain ⟨⟨_,i,hi⟩,hw⟩ := legal_cons.mp hw
      rw [elapsed_cons,add_comm,flow_add,endpoint_cons,ih hw,hi]
  rw [he]; exact hg _ hq _ hw.nonneg

end Hold

end OpenLoop
end
