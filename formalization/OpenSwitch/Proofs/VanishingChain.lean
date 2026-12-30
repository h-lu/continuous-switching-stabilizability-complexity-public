module

public import OpenSwitch.Proofs.SineEig

/-!
Characterize Hurwitz matrices by a vanishing product of linear factors with roots in the left
half-plane.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace ExactReal
open Polynomial

def Chain (A : Mat d) (r : ℕ → ℂ) (U : ℕ → CMat d) :=
  U 0 = 1 ∧ U d = 0 ∧
  ∀ i : Fin d, (r i).re < 0 ∧ U (i.val+1) = complexify A * U i.val - (r i) • U i.val

theorem chain_implies {A : Mat d} {r : ℕ → ℂ} {U : ℕ → CMat d} (h : Chain A r U) :
    Hurwitz A := by
  intro z hz
  by_contra! hn
  obtain ⟨x,hx,he⟩ := eig_iff.mp hz
  have hv (k : ℕ) (hk : k ≤ d) : ∃ c : ℂ, c ≠ 0 ∧ (U k).mulVec x = c • x := by
    induction k with
    | zero => exact ⟨1,one_ne_zero,by rw [h.1,Matrix.one_mulVec,one_smul]⟩
    | succ k ih =>
      obtain ⟨c,hc,hu⟩ := ih (by omega)
      obtain ⟨hr,hk⟩ := h.2.2 ⟨k,hk⟩
      have hne : z-r k ≠ 0 := sub_ne_zero.mpr fun he =>
        (show (r k).re < 0 from hr).not_ge (he ▸ hn)
      refine ⟨c*(z-r k),mul_ne_zero hc hne,?_⟩
      rw [show U (k+1) = complexify A * U k - r k • U k from hk,Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec,Matrix.smul_mulVec,hu,Matrix.mulVec_smul,he,smul_smul,
        smul_smul,← sub_smul,mul_sub,mul_comm c (r k)]
  obtain ⟨c,hc,he⟩ := hv d le_rfl
  rw [h.2.1,Matrix.zero_mulVec] at he
  exact (smul_ne_zero hc hx) he.symm

def factors (r : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ((List.range n).map fun i => X - C (r i)).prod

theorem factors_succ (r : ℕ → ℂ) (n : ℕ) :
    factors r (n+1) = (X - C (r n))*factors r n := by
  simp [factors,List.range_succ,mul_comm]

theorem char_factors (A : Mat d) :
    ∃ r, factors r d = (complexify A).charpoly ∧ ∀ i : Fin d, r i ∈ eig A := by
  let B := complexify A
  let p := B.charpoly
  let l := p.roots.toList
  have hp : p.Splits := IsAlgClosed.splits _
  have hm : p.Monic := B.charpoly_monic
  have hl : l.length = d := by
    simp only [l,Multiset.length_toList,← hp.natDegree_eq_card_roots,p,
      Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  let r (i : ℕ) := l.getD i 0
  have he : (List.range d).map r = l := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h h'
      simp [r,List.getElem?_eq_getElem h']
  refine ⟨r,?_,fun i => ?_⟩
  · change factors r d = p
    rw [hp.eq_prod_roots_of_monic hm]
    have hh : (l : Multiset ℂ) = p.roots := Multiset.coe_toList _
    rw [← hh,Multiset.map_coe,Multiset.prod_coe,← he,List.map_map]
    rfl
  · have hm' : r i ∈ p.roots := by
      change l.getD i 0 ∈ _
      have hi : i.val < l.length := by rw [hl]; exact i.isLt
      rw [List.getD_eq_getElem _ _ hi]
      exact Multiset.mem_toList.mp (List.getElem_mem hi)
    have hv := (Polynomial.mem_roots hm.ne_zero).mp hm'
    unfold p at hv
    rw [Polynomial.IsRoot.def,Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
      at hv
    exact eig_iff_det.mpr hv

theorem chain_iff (A : Mat d) : Hurwitz A ↔ ∃ r U, Chain A r U := by
  refine ⟨fun h => ?_,fun ⟨_,_,hv⟩ => chain_implies hv⟩
  obtain ⟨r,he,hr⟩ := char_factors A
  refine ⟨r,fun k => aeval (complexify A) (factors r k),by simp [factors],
    by dsimp only; rw [he, Matrix.aeval_self_charpoly],fun i => ⟨h _ (hr i),?_⟩⟩
  dsimp only
  rw [factors_succ,map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    sub_mul,smul_mul_assoc,one_mul]
end ExactReal

end OpenLoop
end
