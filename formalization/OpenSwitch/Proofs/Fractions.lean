module

public import OpenSwitch.Proofs.Enumerable
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
/-! Normalized polynomial fractions and exact single-digit actions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Digit
open GraphCode GraphCode.Code Relation Polynomial

abbrev Poly := Polynomial ℤ
abbrev Script := Code DigitOp
def D (n : ℕ) : Poly := X^n

variable {z t u : FractionZ} {P Q R S a b : Poly} {e : ℤ}

def cc : Poly →+* ℤ := Polynomial.constantCoeff

@[simp] theorem cc_X : cc X = 0 := by simp [cc]
@[simp] theorem cc_C (i : ℤ) : cc (C i) = i := by simp [cc]

def normed (z : FractionZ) : Prop := cc z.2 = 1

theorem den_ne (h : normed z) : z.2 ≠ 0 := by
  intro he
  have h' : cc z.2 = 1 := h
  simp [he] at h'

theorem eq_refl (h : normed z) : EquivalentZ z z := ⟨h,h,rfl⟩
theorem eq_symm (h : EquivalentZ z t) : EquivalentZ t z := ⟨h.2.1,h.1,h.2.2.symm⟩
theorem eq_trans (h : EquivalentZ z t) (g : EquivalentZ t u) : EquivalentZ z u := by
  refine ⟨h.1,g.2.1,?_⟩
  apply mul_right_cancel₀ (den_ne (z := t) h.2.1)
  linear_combination u.2 * h.2.2 + z.2 * g.2.2

theorem eq_digit (h : EquivalentZ z t) : cc z.1 = cc t.1 := by
  have h₁ : cc z.2 = 1 := h.1
  have h₂ : cc t.2 = 1 := h.2.1
  simpa [h₁,h₂] using congrArg cc h.2.2

theorem D₀ : D 0 = 1 := pow_zero _
theorem D₁ : D 1 = X := pow_one _
theorem D_add (a b : ℕ) : D (a+b) = D a * D b := pow_add _ _ _
theorem D_mul (a b : ℕ) : D (a*b) = D a ^ b := pow_mul _ _ _
theorem cc_D {n : ℕ} (hn : 0 < n) : cc (D n) = 0 := by
  simp [D,zero_pow hn.ne']

structure Rep (z : FractionZ) (P Q : Poly) : Prop where
  norm : normed z
  denom : cc Q = 1
  cross : X*z.1*Q = P*z.2

theorem Rep.eq (h : Rep z P Q) (g : Rep t P Q) : EquivalentZ z t := by
  refine ⟨h.norm,g.norm,?_⟩
  apply mul_left_cancel₀ (show X*Q ≠ 0 from mul_ne_zero X_ne_zero (by
    intro hh; have hc := h.denom; simp [hh] at hc))
  linear_combination t.2 * h.cross - z.2 * g.cross

theorem Rep.change (h : Rep z P Q) (g : EquivalentZ z t) : Rep t P Q := by
  refine ⟨g.2.1,h.denom,?_⟩
  apply mul_right_cancel₀ (den_ne h.norm)
  linear_combination t.2 * h.cross - X*Q * g.2.2

theorem Rep.coeff (h : Rep z (X*P) Q) : cc z.1 = cc P := by
  have he : z.1 * Q = P * z.2 := by
    apply mul_left_cancel₀ X_ne_zero
    simpa only [mul_assoc] using h.cross
  have hc : cc z.2 = 1 := h.norm
  simpa [hc,h.denom] using congrArg cc he

theorem Rep.no_const (h : Rep z P Q) : cc P = 0 := by
  have hc : cc z.2 = 1 := h.norm
  simpa [hc] using (congrArg cc h.cross).symm

theorem period_rep {n : ℕ} (hn : 0 < n) : Rep (periodic n) (D n) (1-D n) := by
  have hc : cc (1-D n) = 1 := by simp [cc_D hn]
  refine ⟨hc,hc,?_⟩
  change X * (X^(n-1)) * (1-D n) = D n*(1-D n)
  rw [← pow_succ',Nat.sub_add_cancel hn]
  rfl

theorem period_inj {n l : ℕ} (hn : 0 < n) (hl : 0 < l)
    (h : EquivalentZ (periodic n) (periodic l)) : n = l := by
  have he := (period_rep hn).change h
  have hh := he.cross
  change X * (X^(l-1)) * (1-D n) = D n*(1-D l) at hh
  rw [← pow_succ',Nat.sub_add_cancel hl] at hh
  change D l * (1-D n) = _ at hh
  have h' : D l = D n := by linear_combination hh
  simpa [D] using congrArg Polynomial.natDegree h'.symm

def op (a : Poly) (e : ℤ) (b : Poly) : DigitOp := ⟨X*a,e,X*b⟩
def del (a : Poly) (e : ℤ) (b : Poly) : Script := .atom (op a e b)
def digit (z : FractionZ) := cc z.1
def Small (z : FractionZ) := normed z ∧ |digit z| ≤ 3

theorem del_digit (h : Run digitMove (del a e b) z t) : digit z = e := h.2.1

theorem del_exists (a b : Poly) (hn : normed z) (he : digit z = e) :
    ∃ t, Run digitMove (del a e b) z t := by
  let L := z.2 + X*a*z.1
  have h₁ : cc z.2 = 1 := hn
  have h₂ : cc z.1 = e := he
  have hl : cc L = 1 := by simp [L,h₁]
  have hd : X ∣ z.1 - C e * L := X_dvd_iff.mpr (show cc (z.1 - C e * L) = 0 by simp [hl,h₂])
  obtain ⟨N,hN⟩ := hd
  exact ⟨_,hn,he,N,hN.symm,eq_refl (z := (N,L+X*b*N))
    (show cc (L+X*b*N) = 1 by simp [hl])⟩

theorem del_out (h : Rep z (X*P) Q) (he : Run digitMove (del a e b) z t) :
    let L := Q+a*(X*P)
    let N := P-C e*L
    Rep t N (L+b*N) := by
  let L := Q+a*(X*P)
  let N := P-C e*L
  have hd : cc P = e := h.coeff.symm.trans (del_digit he)
  have hl : cc L = 1 := by simp [L,h.denom]
  have hn : cc N = 0 := by simp [N,hd,hl]
  obtain ⟨_,_,n,he,ht⟩ := he
  change X * n = z.1 - C e * (z.2 + X * a * z.1) at he
  apply Rep.change _ ht
  refine ⟨ht.1,?_,?_⟩
  · change cc (L+b*N) = _
    simp [hl,hn]
  · change X*n*(L+b*N) = N*(z.2+X*a*z.1+X*b*n)
    have hh : z.1 * Q = P * z.2 := by
      apply mul_left_cancel₀ X_ne_zero
      simpa only [mul_assoc] using h.cross
    unfold N L
    linear_combination (Q+a*(X*P)) * he + hh

end Digit
end OpenLoop
end
