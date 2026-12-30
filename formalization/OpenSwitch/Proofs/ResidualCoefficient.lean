module

public import OpenSwitch.Proofs.Homogenize
/-! The fixed matrices and variable readout for the weighted residual. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Coefficient

variable {q ν : ℕ} 
open MvPolynomial

open Represented
variable (P : MvPolynomial (Fin (q+1)) ℤ)

theorem Represented.nat (k : ℕ) : Represented (m := m) (fun _ _ => (k:ℝ)) := by
  simpa using const (m := m) (k:ℤ)

theorem coeff_repr (β : Fin (q+1) →₀ ℕ) :
    Represented (m := m) (fun e _ => ((specializeAt P e).coeff β:ℝ)) := by
  simpa using rational (m := m) (coeff_pr P β)

theorem height_repr : Represented (m := m) (fun e _ =>
    ∑ β ∈ (specializeAt P e).support, |((specializeAt P e).coeff β:ℝ)|) := by
  let S := P.support.image (liftPow (deg P))
  refine Represented.congr (sum S (fun β e (_ : Vec m) => |((specializeAt P e).coeff β:ℝ)|)
    (fun β _ => ?_)) fun e _ => ?_
  · simpa using rational (m := m) (Primrec.rat_abs.comp (coeff_pr P β))
  · symm
    refine Finset.sum_subset (supp_le P e) fun β _ hβ => ?_
    simp [not_ne_iff.mp (mt mem_support_iff.mpr hβ)]

theorem eval_repr (x : Fin (q+1) → Fin m) : Represented (fun e t =>
    evalZ (specializeAt P e) (t ∘ x)) := by
  let S := P.support.image (liftPow (deg P))
  refine Represented.congr (sum S (fun β e t =>
    ((specializeAt P e).coeff β:ℝ) * ∏ i, t (x i) ^ β i) (fun β _ => ?_)) fun e t => ?_
  · apply (coeff_repr P β).mul
    exact prod Finset.univ (fun i (_ : ℕ) t => t (x i) ^ β i) (fun i _ => (time (x i)).pow _)
  · rw [evalZ,eval₂_eq']
    symm
    refine Finset.sum_subset (supp_le P e) fun β _ hβ => ?_
    simp [not_ne_iff.mp (mt mem_support_iff.mpr hβ)]

theorem residual_repr (x y : Fin (q+1) → Fin m) :
    Represented (fun e t => residual (deg P) (specializeAt P e) (t ∘ x) (t ∘ y)) := by
  have h2 : Represented (m := m) (fun _ _ => 2) := by simpa using const (m := m) 2
  have h3 : Represented (m := m) (fun _ _ => 3) := by simpa using const (m := m) 3
  have h4 : Represented (m := m) (fun _ _ => 4) := by simpa using const (m := m) 4
  have h100 : Represented (m := m) (fun _ _ => 100) := by simpa using const (m := m) 100
  have hB := one.add (sum Finset.univ (fun i (_ : ℕ) t => t (x i)) (fun i _ => time _))
  have hL := one.add (((nat (deg P)).mul (h2.pow (deg P))).mul (height_repr P))
  have hs := sum Finset.univ (fun i (_ : ℕ) t => Real.sin (t (x i)) ^ 2)
    (fun i _ => (sine _).pow 2)
  have hb := ((((time (x 0)).sub h3).mul (h4.sub (time (x 0)))).sub (time (y 0))).pow 2
  have hy := sum Finset.univ (fun i : Fin q => fun (_ : ℕ) t =>
    (t (x i.succ) - 1 - t (y i.succ)) ^ 2)
    (fun i _ => (((time _).sub one).sub (time _)).pow 2)
  exact (((h100.mul hL).mul (hB.pow (deg P + 1))).pow 2).mul
    (((hs.add hb).add ((eval_repr P x).pow 2)).add hy)

def xIdx (i : Fin (q+1)) := (i.castAdd (q+1)).succ
def yIdx (i : Fin (q+1)) := (i.natAdd (q+1)).succ

theorem coefficients : CoefficientFamily (deg P) (specializeAt P) := by
  obtain ⟨r,L,v,u,hr,hu,hc,hp,he⟩ :=
    ((time 0).mul ((residual_repr P xIdx yIdx).sub one)).realizeCoeff
  refine ⟨r,L,v,u,hr,hu,hc,hp,fun e => ⟨?_,?_⟩⟩
  · have hz := he e 0
    rw [show mix (realize L) 0 = 0 by simp [mix],NormedSpace.exp_zero,gain_one_pairQ] at hz
    simp at hz
    exact hz
  · intro s x y _ _
    let t : Vec ((q+1)+(q+1)+1) := Fin.cons s (Fin.append x y)
    have hx : t ∘ xIdx = x := by ext i; simp [t,xIdx]
    have hy : t ∘ yIdx = y := by ext i; exact Fin.append_right x y i
    simpa only [hx,hy,show t 0 = s from rfl] using he e t

end Coefficient
end OpenLoop
end
