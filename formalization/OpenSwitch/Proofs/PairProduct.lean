module

public import OpenSwitch.Proofs.PositiveCoeffs

/-!
Group all pairs of complex roots into real factors, taking account of conjugation and
multiplicity.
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


open Polynomial ComplexConjugate

def difference (t : ℝ) (a b : ℂ) := (t:ℂ)-a-conj b
def block (t : ℝ) (a : ℂ) (l : List ℂ) := (l.map (difference t a)).prod
def rectangle (t : ℝ) (l : List ℂ) := (l.map (fun a => block t a l)).prod

theorem real_eval (t : ℝ) (a : ℂ) :
    Complex.ofReal ((realFactor a).eval t) = difference t a a := by
  rw [difference,sub_sub,Complex.add_conj]
  simp [realFactor]
  ring

theorem quad_eval (t : ℝ) (a b : ℂ) :
    Complex.ofReal ((conjugateFactor a b).eval t) = difference t a b * difference t b a := by
  have he : difference t b a = conj (difference t a b) := by
    simp [difference]
    ring
  rw [he,Complex.mul_conj]
  simp [conjugateFactor,Complex.normSq_apply,difference]
  ring

theorem mixed_eval (t : ℝ) (a : ℂ) (l : List ℂ) :
    Complex.ofReal ((mixedFactor a l).eval t) = block t a l * (l.map fun b => difference t b a).prod := by
  induction l with
  | nil => simp [mixedFactor,block]
  | cons b l ih =>
    rw [mixedFactor,eval_mul,Complex.ofReal_mul,quad_eval,ih]
    simp only [block,List.map_cons,List.prod_cons]
    ring

theorem rectangle_cons (t : ℝ) (a : ℂ) (l : List ℂ) :
    rectangle t (a::l) = difference t a a * (block t a l *
      (l.map fun b => difference t b a).prod) * rectangle t l := by
  have he (b : ℂ) : block t b (a::l) = difference t b a * block t b l := rfl
  simp only [rectangle,List.map_cons,List.prod_cons,he,List.prod_map_mul]
  ring

theorem pair_eval (t : ℝ) (l : List ℂ) :
    Complex.ofReal ((pairProduct l).eval t) = rectangle t l := by
  induction l with
  | nil => simp [pairProduct,rectangle]
  | cons a l ih =>
    rw [pairProduct,eval_mul,eval_mul,Complex.ofReal_mul,Complex.ofReal_mul,real_eval,
      mixed_eval,ih,rectangle_cons]

theorem pair_zero {z : ℂ} {l : List ℂ} (h : z ∈ l) :
    (pairProduct l).eval (2*z.re) = 0 := by
  apply Complex.ofReal_injective
  rw [pair_eval,Complex.ofReal_zero,rectangle,List.prod_eq_zero_iff]
  refine List.mem_map.mpr ⟨z,h,?_⟩
  rw [block,List.prod_eq_zero_iff]
  exact List.mem_map.mpr ⟨z,h,by rw [difference,sub_sub,Complex.add_conj,sub_self]⟩

def liftPoly (p : Uni) := p.map Complex.ofRealHom
theorem conj_lift (p : Uni) : (liftPoly p).map (conj : ℂ →+* ℂ) = liftPoly p := by
  have hh : (conj : ℂ →+* ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    apply RingHom.ext; exact Complex.conj_ofReal
  rw [liftPoly,Polynomial.map_map,hh]

theorem lift_conj_roots (p : Uni) :
    (liftPoly p).roots.map conj = (liftPoly p).roots := by
  rw [← (IsAlgClosed.splits (liftPoly p)).roots_map (conj : ℂ →+* ℂ),conj_lift]

end Decision
end OpenLoop
end
