module

public import OpenSwitch.Proofs.PairProduct
public import OpenSwitch.Proofs.SineEig

/-!
Form a resultant for sums of roots and characterize Hurwitz stability by coefficient signs.

The resultant has as roots the sums of one characteristic root and the conjugate of another.
Pairing the off-diagonal terms gives real quadratics. If all real parts are negative, every
coefficient is positive. A root with nonnegative real part gives a nonnegative real zero from
the corresponding diagonal term.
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

def rootsOf (p : Uni) := (liftPoly p).roots.toList
theorem roots_length (p : Uni) : (rootsOf p).length = p.natDegree := by
  rw [rootsOf,Multiset.length_toList,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    liftPoly,natDegree_map]

theorem block_eval {p : Uni} (hp : p.Monic) (t : ℝ) (a : ℂ) :
    eval ((t:ℂ)-a) (liftPoly p) = block t a (rootsOf p) := by
  have hm : (liftPoly p).Monic := hp.map _
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic hm,
    ← lift_conj_roots p,Multiset.map_map]
  let l := rootsOf p
  have he : (l : Multiset ℂ) = (liftPoly p).roots := Multiset.coe_toList _
  rw [← he,Multiset.map_coe,Multiset.prod_coe]
  rfl

theorem bound_flipped (t : ℝ) (p : Uni) : (p.comp (C t-X)).natDegree ≤ p.natDegree := by
  rw [natDegree_comp]
  simpa using Nat.mul_le_mul_left p.natDegree
    (show (C t-X).natDegree ≤ 1 from (natDegree_sub_le ..).trans (by simp))

theorem sum_resultant {p : Uni} (hp : p.Monic) (t : ℝ) :
    resultant p (p.comp (C t-X)) p.natDegree p.natDegree =
      (pairProduct (rootsOf p)).eval t := by
  let q := p.comp (C t-X)
  have hh : (liftPoly q).natDegree ≤ p.natDegree := by
    rw [liftPoly,natDegree_map]; exact bound_flipped t p
  apply Complex.ofReal_injective
  rw [pair_eval]
  change Complex.ofRealHom (resultant p q p.natDegree p.natDegree) = _
  rw [← resultant_map_map]
  change resultant (liftPoly p) (liftPoly q) _ _ = _
  have he : (liftPoly p).natDegree = p.natDegree := natDegree_map _
  have hk := resultant_eq_prod_eval (liftPoly p) (liftPoly q) p.natDegree hh (IsAlgClosed.splits _)
  rw [he,show (liftPoly p).leadingCoeff = 1 from (hp.map _).leadingCoeff,one_pow,one_mul] at hk
  rw [hk,rectangle]
  have hs : ((rootsOf p) : Multiset ℂ) = (liftPoly p).roots := Multiset.coe_toList _
  rw [← hs,Multiset.map_coe,Multiset.prod_coe]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  change eval a (liftPoly q) = _
  unfold q liftPoly
  rw [Polynomial.map_comp,Polynomial.map_sub,map_C,map_X,eval_comp,eval_sub,eval_C,eval_X]
  exact block_eval hp t a

def characteristic (A : Mat n) (x : ℝ) := (Matrix.scalar (Fin n) x - A).det
def sumTest (A : Mat n) (t : ℝ) :=
  eliminant n (characteristic A) (fun u => characteristic A (t-u))
def hurTest (A : Mat n) (j : ℕ) := takeCoeff (n^2) (sumTest A) j

theorem charDegree (A : Mat n) : A.charpoly.natDegree = n := by
  simp [Matrix.charpoly_natDegree_eq_dim]

theorem sumTest_eval (A : Mat n) (t : ℝ) :
    sumTest A t = (pairProduct (rootsOf A.charpoly)).eval t := by
  rw [sumTest,← sum_resultant A.charpoly_monic,charDegree]
  apply eliminant_eq (charDegree A).le ((bound_flipped t A.charpoly).trans (charDegree A).le)
    (fun u => Matrix.eval_charpoly ..)
  intro u; simp [characteristic,Matrix.eval_charpoly]

theorem root_spectrum (A : Mat n) (z : ℂ) : z ∈ rootsOf A.charpoly ↔ z ∈ eig A := by
  rw [rootsOf,Multiset.mem_toList,liftPoly,← Matrix.charpoly_map,
    Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot.def,
    Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
  exact eig_iff_det.symm

theorem hurTest_iff (A : Mat n) : Hurwitz A ↔ ∀ j ≤ n^2, 0 < hurTest A j := by
  have he : (rootsOf A.charpoly).length = n := (roots_length _).trans (charDegree A)
  have hd := pair_degree (rootsOf A.charpoly)
  rw [he] at hd
  have hh (j) : hurTest A j = (pairProduct (rootsOf A.charpoly)).coeff j := by
    rw [hurTest,show sumTest A = fun t => (pairProduct (rootsOf A.charpoly)).eval t from
      funext (sumTest_eval A),extract_coeff hd]
  simp only [hh]
  constructor
  · intro h
    have hu := pair_full (l:=rootsOf A.charpoly) fun z hz => h _ ((root_spectrum A z).mp hz)
    rw [he] at hu
    exact hu.2
  · intro h z hz
    by_contra! hu
    have hf : Full (n^2) (pairProduct (rootsOf A.charpoly)) := ⟨hd,h⟩
    exact (hf.positive (mul_nonneg (by norm_num) hu)).ne' (pair_zero ((root_spectrum A z).mpr hz))

end Decision
end OpenLoop
end
