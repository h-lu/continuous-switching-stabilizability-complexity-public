module

public import OpenSwitch.Proofs.Frames

/-!
Relate the frame, scalar gain and boost chosen at each incoming edge.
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

abbrev frame (P : Preset m n h) (i : Fin n) := (P.edge i).destFrame
abbrev factor (P : Preset m n h) (s : Fin h) := (P.edge (P.vertex s)).a
abbrev operation (P : Preset m n h) (s : Fin h) := factor P s • slotBoost P s

theorem frame_diag (ha : FixedData A P) (i : Fin n) :
    ∃ c : QVec 2, (∀ k, 0 < c k) ∧ frame P i = Matrix.diagonal c := by
  have hg : 0 < (P.G:ℚ) := by exact_mod_cast (show 0 < P.G by have := ha.1; omega)
  have one : ∃ c : QVec 2, (∀ k, 0 < c k) ∧ (1 : RatMat 2) = Matrix.diagonal c :=
    ⟨fun _ => 1,fun _ => one_pos,by simp⟩
  unfold frame
  rcases edge_compatible ha.2.2.2.1 (prev_next i) with ⟨_,h,_⟩|⟨_,h⟩|⟨_,h⟩
  · rw [h]; exact one
  · rw [h]; exact ⟨_,by intro k; fin_cases k <;> simp [hg],rfl⟩
  · rw [h]; exact one

theorem frame_inv (ha : FixedData A P) (i : Fin n) : (frame P i)⁻¹ * frame P i = 1 := by
  obtain ⟨c,hc,he⟩ := frame_diag ha i
  rw [he]
  apply Matrix.nonsing_inv_mul
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => (hc j).ne')

theorem special_inv {G : ℕ} (hG : 0 < G) : (specialFrame G)⁻¹ =
    Matrix.diagonal ![(G:ℚ)⁻¹,G] := by
  have hg : (G : ℚ) ≠ 0 := by exact_mod_cast hG.ne'
  have hh : specialFrame G * Matrix.diagonal ![(G:ℚ)⁻¹,G] = 1 := by
    rw [specialFrame,Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hg]
  exact Matrix.inv_eq_right_inv hh

structure EdgeData (F : RatMat 2) (e : EdgeSpec m) (H : RatMat 3) (u : QVec 2)
    (v : Vec 2) (θ γ : ℝ) : Prop where
  unit : length₂ v = 1
  positive : 0 < θ
  scale : 0 < γ
  amp : 0 < (e.a:ℝ)
  mat : realMat H = boost v θ
  low : (e.a:ℝ)*Real.exp (-θ) < e.μ
  high : (e.μ:ℝ) < (e.a:ℝ)*Real.exp θ
  axes : realMat (e.destFrame⁻¹*F) =
    (e.a:ℝ) • (1 : Mat 2) + ((e.μ:ℝ)-e.a) • outer v v
  direction : asReal (Matrix.vecMul u F) = γ • v

theorem axis_id {d : QVec 2} {v : Vec 2} {θ : ℝ}
    (h : 0 < θ) (he : Real.exp θ = (E:ℝ)) (hm : realMat (axisBoost E d) = boost v θ) :
    v = asReal d := by
  have hp : 0 < E := by exact_mod_cast (he ▸ Real.exp_pos θ : 0 < (E:ℝ))
  rw [axis_eq hp,← he,Real.log_exp] at hm
  have hs := (Real.sinh_pos_iff.mpr h).ne'
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hs (congrFun (congrFun hm.symm 0) 1)
  · exact mul_left_cancel₀ hs (congrFun (congrFun hm.symm 0) 2)

theorem gain_ineq {G : ℕ} {θ : ℝ} (hg : 1 < G) (hE : (G:ℚ)^2 < E)
    (he : Real.exp θ = (E:ℝ)) :
    (G:ℝ)*Real.exp (-θ) < (G:ℝ)⁻¹ ∧ (G:ℝ)⁻¹ < (G:ℝ)*Real.exp θ := by
  have h : (1:ℝ) < G := by exact_mod_cast hg
  have hh : (G:ℝ)^2 < Real.exp θ := by rw [he]; exact_mod_cast hE
  have hp := Real.exp_pos θ
  rw [Real.exp_neg]
  constructor
  · field_simp; linarith
  · have hx : 1 < Real.exp θ := by nlinarith
    exact lt_trans (inv_lt_one_of_one_lt₀ h) (one_lt_mul_of_lt_of_le h hx.le)

theorem details (ha : FixedData A P) (he : NextVertex j (P.vertex s)) :
    ∃ v θ γ, EdgeData (frame P j) (P.edge (P.vertex s)) (slotBoost P s)
      (P.column (P.vertex s)) v θ γ := by
  let i := P.vertex s
  obtain ⟨v,θ,hv,ht,hm,hE,hc⟩ := ha.2.2.2.2.2 s
  change realMat (slotBoost P s) = boost v θ at hm
  have hg := ha.1
  have hgr : 1 < (P.G:ℝ) := by exact_mod_cast hg
  have hp : 0 < (P.G:ℝ) := by linarith
  have hg' : 0 < P.G := by omega
  have hq := edge_compatible ha.2.2.2.1 he
  change Compatible _ _ (frame P j) (P.edge i) at hq
  change (P.edge i).amplifier = true → _ at hE
  change (if (P.edge i).amplifier = true ∨ (P.edge i).secondOp.isSome = true then
      asReal (P.column i) = v else asReal (P.column i) = Real.sinh θ • v ∨
        ((v 0 = 0 ∨ v 1 = 0) ∧ asReal (P.column i) = v)) at hc
  change ∃ v θ γ, EdgeData (frame P j) (P.edge i) (slotBoost P s) (P.column i) v θ γ
  rcases hq with ⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨γ,hγ,hh⟩ : ∃ γ : ℝ, 0 < γ ∧ asReal (P.column i) = γ • v := by
      split at hc
      · exact ⟨1,one_pos,by simp [hc]⟩
      · rcases hc with h|⟨_,h⟩
        · exact ⟨_,Real.sinh_pos_iff.mpr ht,h⟩
        · exact ⟨1,one_pos,by simp [h]⟩
    refine ⟨v,θ,γ,hv,ht,hγ,by simp [h₃],hm,?_,?_,?_,?_⟩
    · simpa [h₃,h₄] using Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
    · simpa [h₃,h₄] using Real.one_lt_exp_iff.mpr ht
    · simp [h₁,h₂,h₃,h₄]
    · simpa [h₁] using hh
  · have hθ := hE (by rw [h₂])
    have hc' : asReal (P.column i) = v := by rw [ite_eq_left (Or.inl (by rw [h₂]))] at hc; exact hc
    have hv' : v = ![1,0] := by
      have hw : slotBoost P s = axisBoost P.E ![1,0] := by
        change chosen (P.edge i) _ = _; rw [h₂]; simp [chosen]
      rw [hw] at hm
      rw [axis_id ht hθ hm]; ext k; fin_cases k <;> simp [asReal]
    obtain ⟨hl,hu⟩ := gain_ineq hg ha.2.1 hθ
    refine ⟨v,θ,1,hv,ht,one_pos,?_,hm,?_,?_,?_,?_⟩
    · simpa [h₂] using hp
    · simpa [h₂] using hl
    · simpa [h₂] using hu
    · rw [h₁,h₂,mul_one,special_inv hg',hv']
      ext a b; fin_cases a <;> fin_cases b <;> simp [realMat,outer]
    · simp [h₁,hc']
  · have hθ := hE (by rw [h₂])
    have hc' : asReal (P.column i) = v := by rw [ite_eq_left (Or.inl (by rw [h₂]))] at hc; exact hc
    have hv' : v = ![0,1] := by
      have hw : slotBoost P s = axisBoost P.E ![0,1] := by
        change chosen (P.edge i) _ = _; rw [h₂]; simp [chosen]
      rw [hw] at hm
      rw [axis_id ht hθ hm]; ext k; fin_cases k <;> simp [asReal]
    obtain ⟨hl,hu⟩ := gain_ineq hg ha.2.1 hθ
    refine ⟨v,θ,(P.G:ℝ)⁻¹,hv,ht,inv_pos.mpr hp,?_,hm,?_,?_,?_,?_⟩
    · simpa [h₂] using hp
    · simpa [h₂] using hl
    · simpa [h₂] using hu
    · rw [h₁,h₂,hv']
      simp only [inv_one,one_mul]
      ext a b; fin_cases a <;> fin_cases b <;> simp [realMat,outer,specialFrame]
    · rw [h₁]
      ext k
      simp only [specialFrame,asReal,Matrix.vecMul_diagonal,Rat.cast_mul,Pi.smul_apply,smul_eq_mul]
      rw [show ((P.column i k:ℚ):ℝ) = v k from congrFun hc' k,hv']
      fin_cases k <;> simp

end PolyCircuit
end OpenLoop
end
