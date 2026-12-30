module

public import OpenSwitch.Proofs.EdgeCap

/-!
Control the perturbation of a jump by a uniform budget for its matrix entries.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace PolyCircuit
variable {D E : ℚ} {M N : RatMat 2} {X Y : Vec 3}

variable {h : ℕ} {P : Preset m n h} {A : Table m 2} {i j k : Fin n} {s : Fin h}

variable {H K : ℝ} {ε L : ℚ}

theorem deep_condition (ha : FixedData A P) (hc : Cap P H) (s : Fin h) :
    Condition (H^2) (asReal (deep P s)) := by
  obtain ⟨v,θ,γ,hd⟩ := details ha (prev_next (P.vertex s))
  have he := scalar_ratio hd.amp hd.positive (hc.upper s hd.mat ha).2 hd.low (slot_amp ha hc hd)
  dsimp only [deep,factor]
  rw [hd.inward_eq]
  apply Condition.scale _ (inv_pos.mpr hd.scale).le
  let e := P.edge (P.vertex s)
  change (e.a:ℝ)*Real.sinh θ ≤ H^2 * ((e.a:ℝ)*Real.sinh θ -
    Real.sqrt ((((e.a:ℝ)*Real.cosh θ-e.μ)*v 0)^2+(((e.a:ℝ)*Real.cosh θ-e.μ)*v 1)^2))
  rw [mul_pow,mul_pow,← mul_add,unit_sq hd.unit,mul_one,Real.sqrt_sq_eq_abs]
  exact he

theorem pole_condition (ha : FixedData A P) (hc : Cap P H)
    (hn : j ≠ P.vertex s) (hh : ¬ NextVertex j (P.vertex s)) :
    Condition (H^2) (asReal (pole P s j)) := by
  have hb := (geometry ha (P.vertex s)).2.1
  have ht := (ha.2.2.2.2.1.2.2.2 _ _ (prev_next (P.vertex s))).2 j hn
    (by rintro rfl; exact hh (prev_next _))
  dsimp only [pole]
  rw [as_smul]
  apply (deep_condition ha hc s).scale
  rw [Rat.cast_nonneg,proj_pair]
  exact (div_pos ht (pair_pos hb)).le

theorem Condition.perturb (h : Condition (H^2) Y)
    (ht : X 0 ≤ K) (hl : -K ≤ leastValue X) (hy : 2*K ≤ leastValue Y) :
    Condition (2*H^2+1) (X+Y) := by
  rw [Condition,Pi.add_apply]
  have hh := least_add X Y
  unfold Condition at h
  have h₁ : K ≤ leastValue (X+Y) := by linarith
  have h₂ : leastValue Y ≤ 2*leastValue (X+Y) := by linarith
  linarith only [ht,h,h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg H)]

def errorMass (P : Preset m n h) (s : Fin h) (j : Fin n) :=
  Search.sizeQ (crossRead P s j 1) + Search.sizeQ (crossRead P s j (-1))

def budget (P : Preset m n h) (H : ℚ) :=
  16*H + ∑ s, ∑ j, errorMass P s j

theorem cost_bounds (P : Preset m n h) {H : ℚ} (hp : 1 ≤ (H:ℝ)) :
    16*(H:ℝ) ≤ budget P H ∧ ∀ s j, errorMass P s j ≤ budget P H := by
  have hr : 1 ≤ H := by exact_mod_cast hp
  have hh (s : Fin h) (j : Fin n) : 0 ≤ errorMass P s j := by
    unfold errorMass Search.sizeQ; positivity
  have hs (s) : 0 ≤ ∑ j, errorMass P s j := Finset.sum_nonneg fun _ _ => hh _ _
  constructor
  · exact_mod_cast (show 16*H ≤ budget P H from le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hs _))
  intro s j
  exact (Finset.single_le_sum (f := errorMass P s) (fun _ _ => hh _ _) (Finset.mem_univ j)).trans
    ((Finset.single_le_sum (f := fun s => ∑ j, errorMass P s j) (fun _ _ => hs _) (Finset.mem_univ s)).trans
      (le_add_of_nonneg_left (by linarith)))

theorem scaled_upper {M : Mat 3} {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hx : Lorentz X) :
    (a • M.mulVec X) 0 ≤ Search.mass M*X 0 := by
  have hh := (scaled_min (M := -M) ha hb hx).trans (least_le _)
  simpa [Search.mass,Matrix.neg_mulVec] using hh

theorem jump_condition (ha : FixedData A P) (hc : Cap P H)
    (hn : j ≠ P.vertex s) (hh : ¬ NextVertex j (P.vertex s))
    (hl : errorMass P s j ≤ L) (hx : Lorentz X) :
    Condition (2*H^2+1) ((realMat (crossRead P s j (fitted P L))).mulVec X) := by
  let ε := fitted P L
  let B := realMat (crossRead P s j 1)
  let C := realMat (crossRead P s j (-1))
  have he : 0 < ε := fitted_pos _ _
  obtain ⟨_,hu,hb⟩ := fit_bound P (price P L)
  have h₀ := hb s j
  obtain ⟨hp,hm⟩ := margin_spec (pole_pos ha hn hh)
  have hf := (div_le_iff₀ hp).mp ((le_abs_self _).trans h₀)
  have hq : (price P L:ℝ) + Search.mass B + Search.mass C ≤
      ((ε:ℝ)⁻¹-ε)*(margin (pole P s j) : ℝ) := by
        simpa [B,C,ε,fitted] using (Rat.cast_le (K := ℝ)).mpr hf
  have h₃ : Search.mass B+Search.mass C ≤ (L:ℝ) := by simpa [errorMass] using (Rat.cast_le (K := ℝ)).mpr hl
  have hg : 0 ≤ (ε:ℝ)⁻¹-ε := by
    have he' : 0 ≤ ε⁻¹-ε := (abs_nonneg _).trans h₀
    exact_mod_cast he'
  rw [jump_formula P s j he,realMat_add,realMat_add,realMat_smul,realMat_smul,realMat_smul,
    Matrix.add_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,first_real]
  push_cast
  have he' : 0 < (ε:ℝ) := by exact_mod_cast he
  have hu' : (ε:ℝ) ≤ 1 := by exact_mod_cast (show ε ≤ 1 from hu)
  have h₁ : 0 ≤ (1+(ε:ℝ))/2 := by linarith
  have h₂ : (1+(ε:ℝ))/2 ≤ 1 := by linarith
  have h₄ : 0 ≤ (1-(ε:ℝ))/2 := by linarith
  have h₅ : (1-(ε:ℝ))/2 ≤ 1 := by linarith
  apply Condition.perturb (K := Search.mass B*X 0 + Search.mass C*X 0)
    (((pole_condition ha hc hn hh).scale (lor_time hx)).scale hg)
  · exact add_le_add (scaled_upper h₁ h₂ hx) (scaled_upper h₄ h₅ hx)
  · rw [neg_add]
    exact (add_le_add (scaled_min h₁ h₂ hx) (scaled_min h₄ h₅ hx)).trans (least_add _ _)
  · rw [least_smul hg,least_smul (lor_time hx),← add_mul,← mul_assoc,
      mul_left_comm ((ε:ℝ)⁻¹-ε),mul_comm (X 0)]
    apply mul_le_mul_of_nonneg_right _ (lor_time hx)
    exact (show 2*(Search.mass B+Search.mass C) ≤ (price P L:ℝ) + Search.mass B + Search.mass C by
      linarith [(price_spec ha L).1]).trans (hq.trans (mul_le_mul_of_nonneg_left hm hg))

end PolyCircuit
end OpenLoop
end
