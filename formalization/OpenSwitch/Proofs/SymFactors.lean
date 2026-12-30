module

public import OpenSwitch.Proofs.Hyperbolic

/-!
Decompose planar shears into symmetric factors whose normalized actions are boosts or the
identity.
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

abbrev square (a b d : ℚ) : RatMat 2 := !![a,b;b,d]
variable {a b d : ℚ}

theorem nonscalar (hd : 0 < a*d-b^2) (hn : a ≠ d ∨ b ≠ 0) :
    IsBoost (actQ (square a b d)) := by
  let Δ := a*d-b^2
  let c := (a^2+2*b^2+d^2)/(2*Δ)
  let x := (a^2-d^2)/(2*Δ)
  let y := (a*b+b*d)/Δ
  have hp : 0 < Δ := hd
  have ht : a+d ≠ 0 := by
    intro h
    have he : a = -d := by linarith
    rw [he] at hd; nlinarith [sq_nonneg d,sq_nonneg b]
  have hc : 1 < c := by
    rw [show c=(a^2+2*b^2+d^2)/(2*Δ) from rfl,lt_div_iff₀ (by positivity)]
    unfold Δ
    rcases hn with h|h
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h),sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (a-d)]
  have he : x^2+y^2 = c^2-1 := by
    unfold x y c; field_simp; unfold Δ; ring
  have hm : c+1 = (a+d)^2/(2*Δ) := by
    unfold c; field_simp; unfold Δ; ring
  suffices actQ (square a b d) = boostForm c x y by
    rw [this]; exact isBoost_of_form hc he
  have hdet : (square a b d).det = Δ := by simp [square,Matrix.det_fin_two,Δ,pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actQ,quad,hdet,square,boostForm,hm]
    <;> dsimp only [x,y,c]
    <;> field_simp [hp.ne',ht] <;> (try unfold Δ) <;> ring

theorem scalar_act (hd : d ≠ 0) : actQ (square d 0 d) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [actQ,square,Matrix.det_fin_two,quad] <;> field_simp

def Factors (M : RatMat 2) (k : ℕ) : Prop :=
  ∃ l : List (RatMat 3), l.length ≤ k ∧ (∀ H ∈ l, IsBoost H) ∧ l.prod = actQ M

theorem sym_factor (hd : 0 < a*d-b^2) : Factors (square a b d) 1 := by
  by_cases h : a=d ∧ b=0
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨[],by simp,by simp,by simp [scalar_act (show a ≠ 0 by intro ha; simp [ha] at hd)]⟩
  · exact ⟨[_],by simp,by simpa using nonscalar hd (not_and_or.mp h),by simp⟩

theorem Factors.mul {k j : ℕ} (hM : Factors M k) (hN : Factors N j) :
    Factors (M*N) (k+j) := by
  obtain ⟨l,hl,hb,he⟩ := hM
  obtain ⟨r,hr,hc,hf⟩ := hN
  refine ⟨l++r,by rw [List.length_append]; omega,?_,by simp [actQ_mul,he,hf]⟩
  intro H h
  exact (List.mem_append.mp h).elim (hb H) (hc H)

theorem Factors.mono {k j : ℕ} (hM : Factors M k) (h : k ≤ j) : Factors M j :=
  hM.imp fun _ ⟨hl,hb⟩ => ⟨hl.trans h,hb⟩

def shear (a : ℚ) : RatMat 2 := !![1,a;0,1]

theorem shear_decomp (a : ℚ) :
    shear a = square 1 0 2 * square (1+2*a^2) (-a) (1/2) * square 1 (2*a) (1+4*a^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [square,shear,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem shear_factors (a : ℚ) : Factors (shear a) 3 := by
  rw [shear_decomp]
  exact ((sym_factor (by norm_num)).mul (sym_factor (by nlinarith))).mul
    (sym_factor (by nlinarith))

theorem transpose_factors (a : ℚ) : Factors (shear a).transpose 3 := by
  have hh (a b d) : (square a b d).transpose = square a b d := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [shear_decomp,Matrix.transpose_mul,Matrix.transpose_mul,hh,hh,hh]
  exact (sym_factor (by nlinarith)).mul
    ((sym_factor (by nlinarith)).mul (sym_factor (by norm_num)))

end PolyCircuit
end OpenLoop
end
