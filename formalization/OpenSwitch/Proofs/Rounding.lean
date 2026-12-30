module

public import OpenSwitch.Proofs.SmallResidual
/-! Rounding soundness and exact positive witnesses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Rounding

variable {q ν e : ℕ} {P : Poly (q+1)} {F : ℕ → Poly (q+1)}

@[simp] theorem point_first (n : Fin q → ℕ) : point n 0 = Real.pi := by simp [point]
@[simp] theorem point_tail (n : Fin q → ℕ) (i : Fin q) :
    point n i.succ = Real.pi * n i := by simp [point]

theorem sound (hF : HomogeneousFamily ν P F) (e : ℕ)
    (x y : Vec (q+1)) (h : ∀ i, 0 ≤ x i ∧ 0 ≤ y i)
    (hr : residual ν (F e) x y < 1) : Rounded P e x := by
  have hx := fun i => (h i).1
  have hy := fun i => (h i).2
  obtain ⟨hs,h₀,he,hl⟩ := parts hx hr
  have hε := (eps_bound (ν := ν) (F := F e) hx).2
  choose k hk hk' using fun i => nearest (hx i) (hs i)
  have h₁ : 2 < x 0 := by
    by_contra! h₂
    nlinarith only [(abs_lt.mp h₀).1,hy 0,hε,h₂]
  have h₂ : x 0 < 5 := by
    by_contra! h₃
    nlinarith only [(abs_lt.mp h₀).1,hy 0,hε,h₃]
  have hp (i) : 1 ≤ k i := by
    by_contra! h'
    have he' : k i = 0 := by omega
    have ht := (abs_le.mp (hk' i)).2
    rw [he',Nat.cast_zero,mul_zero,sub_zero] at ht
    cases i using Fin.cases with
    | zero => linarith
    | succ i => linarith [(abs_lt.mp (hl i)).1,hy i.succ]
  have hfirst : k 0 = 1 := by
    refine le_antisymm ?_ (hp 0)
    by_contra! h'
    have hk₀ : (2:ℝ) ≤ k 0 := by exact_mod_cast h'
    linarith only [mul_le_mul_of_nonneg_left hk₀ Real.pi_pos.le,Real.pi_gt_three,
      (abs_le.mp (hk' 0)).1,hε,h₂]
  let n (i : Fin q) := k i.succ
  refine ⟨n,fun i => hp _,rounded_root hF e n ?_,by simpa [hfirst] using hk 0,
    fun i => hk i.succ⟩
  apply eval_small (hF.2 e).1 hx _ _ he
  · intro i
    cases i using Fin.cases with
    | zero => rw [point_first]; exact Real.pi_pos.le
    | succ i => rw [point_tail]; positivity
  · intro i
    cases i using Fin.cases with
    | zero => simpa [hfirst] using hk' 0
    | succ i => rw [point_tail]; exact hk' i.succ

theorem positive_zero (hF : HomogeneousFamily ν P F) (h : IntegerRoot P e) :
    ∃ x y : Vec (q+1), (∀ i, 0 < x i ∧ 0 < y i) ∧ residual ν (F e) x y = 0 := by
  obtain ⟨n,hn,he⟩ := h
  let y : Vec (q+1) := Fin.cons ((Real.pi-3)*(4-Real.pi)) (fun i => Real.pi*n i-1)
  refine ⟨point n,y,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [point_first]
      exact ⟨Real.pi_pos,mul_pos (sub_pos.mpr Real.pi_gt_three) (sub_pos.mpr Real.pi_lt_four)⟩
    | succ i =>
      rw [point_tail]
      have h₁ : Real.pi ≤ Real.pi * n i :=
        le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hn i)
      exact ⟨Real.pi_pos.trans_le h₁,sub_pos.mpr (by linarith [Real.pi_gt_three])⟩
  · have hs (i) : Real.sin (point n i) = 0 := by
      cases i using Fin.cases with
      | zero => simp
      | succ i => rw [point_tail,mul_comm,Real.sin_nat_mul_pi]
    simp [residual,hs,rounded_eval hF,he,y]

theorem exact_test (hF : HomogeneousFamily ν P F) (e : ℕ) :
    IntegerRoot P e ↔ ∃ x y : Vec (q+1), (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧ residual ν (F e) x y < 1 := by
  constructor
  · intro h
    obtain ⟨x,y,hp,hz⟩ := positive_zero hF h
    exact ⟨x,y,fun i => ⟨(hp i).1.le,(hp i).2.le⟩,hz.trans_lt zero_lt_one⟩
  · rintro ⟨x,y,hp,hr⟩
    obtain ⟨n,hn,he,_⟩ := sound hF e x y hp hr
    exact ⟨n,hn,he⟩

end Rounding
end OpenLoop
end
