module

public import OpenSwitch.Proofs.Generators
public import OpenSwitch.Proofs.RankOne
/-! Enumeration of a finite realization and computation of its readout. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem vectorCode_pr {v : ℕ → QVec d} (h : ∀ i, Primrec (fun e => v e i)) :
    Primrec (fun e => vectorCode (v e)) := by
  induction d with
  | zero => simpa [vectorCode] using (Primrec.const (α := ℕ) ([] : Bits))
  | succ d ih =>
    have hh := ih (v := fun e i => v e i.succ) (fun i => h i.succ)
    simpa only [vectorCode,List.ofFn_succ,List.flatten_cons] using
      Primrec.list_append.comp (ratCode_pr.comp (h 0)) hh

theorem gain_one_pairQ (u v : QVec d) :
    gain (asReal u) 1 (asReal v) = (pairQ u v:ℝ) := by
  simp [gain,pairQ,asReal]

namespace Coefficient

variable {I : Type} [Fintype I] {f : ℕ → Vec m → ℝ}

def Model.table (A : Model I f) (σ : Fin d ≃ I) : Table m d :=
  fun i => (A.L i).submatrix σ σ

theorem Model.commuting (A : Model I f) (σ : Fin d ≃ I) : Commuting (realize (A.table σ)) := by
  intro i j
  change (toField ℝ (A.L i)).submatrix σ σ * (toField ℝ (A.L j)).submatrix σ σ =
    (toField ℝ (A.L j)).submatrix σ σ * (toField ℝ (A.L i)).submatrix σ σ
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,(A.comm i j).eq]

theorem Model.imaginary (A : Model I f) (σ : Fin d ≃ I) (i : Fin m) :
    ∀ z ∈ eig (realize (A.table σ) i), z.re = 0 := by
  intro z hz
  obtain ⟨x,hx,he⟩ := eig_iff.mp hz
  have heq : complexify (realize (A.table σ) i) = (toField ℂ (A.L i)).submatrix σ σ := by
    ext a b; simp [complexify,realize,table,realMat,toField]
  rw [heq,Matrix.submatrix_mulVec_equiv] at he
  apply A.pure i z (x ∘ σ.symm)
  · intro h
    apply hx
    funext j
    simpa using congrFun h (σ j)
  · funext j
    simpa using congrFun he (σ.symm j)

theorem Model.read (A : Model I f) (σ : Fin d ≃ I) (e : ℕ) (t : Vec m) :
    gain (asReal (A.row e ∘ σ)) (NormedSpace.exp (mix (realize (A.table σ)) t))
      (asReal (A.init ∘ σ)) = f e t := by
  let x := fun r => A.state t r ∘ σ
  let B := mix (realize (A.table σ)) t
  have hx : ∀ r, HasDerivAt x (B.mulVec (x r)) r := by
    intro r
    rw [hasDerivAt_pi]
    intro i
    have he : B.mulVec (x r) i = velocity A.L t (A.state t r) (σ i) := by
      simp only [B,mix,Matrix.sum_mulVec,Finset.sum_apply,Matrix.smul_mulVec,Pi.smul_apply,
        smul_eq_mul,velocity]
      refine Finset.sum_congr rfl fun k _ => ?_
      change t k * ((toField ℝ (A.L k)).submatrix σ σ).mulVec (A.state t r ∘ σ) i = _
      rw [Matrix.submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
      rfl
    rw [he]
    exact A.dynamics _ _ _
  have hd : Differentiable ℝ x := fun r => (hx r).differentiableAt
  have hc : ContDiff ℝ 1 x := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hd,?_⟩
    rw [show deriv x = fun r => B.mulVec (x r) from funext fun r => (hx r).deriv]
    exact continuous_const.matrix_mulVec hd.continuous
  have he := flow_solution B hc hx zero_le_one
  have hs : x 0 = asReal (A.init ∘ σ) := funext fun i => A.start t (σ i)
  rw [hs,flow,one_smul] at he
  change gain (asReal (A.row e ∘ σ)) (NormedSpace.exp B) _ = _
  rw [gain,he,← A.readout]
  exact σ.sum_comp (fun i => (A.row e i:ℝ) * A.state t 1 i)

theorem Represented.realizeCoeff (hf : Represented f) :
    ∃ (r : ℕ) (L : Table m r) (v : QVec r) (u : ℕ → QVec r),
      0 < r ∧ EffectiveVector u ∧ Commuting (realize L) ∧
      (∀ i, ∀ z ∈ eig (realize L i), z.re = 0) ∧
      ∀ e t, gain (asReal (u e)) (NormedSpace.exp (mix (realize L) t)) (asReal v) = f e t := by
  obtain ⟨I,hI,hn,⟨A⟩⟩ := hf
  let σ := (Fintype.equivFin I).symm
  exact ⟨_,A.table σ,A.init ∘ σ,fun e => A.row e ∘ σ,Fintype.card_pos,
    (vectorCode_pr (v := fun e => A.row e ∘ σ) fun i => A.effective (σ i)).to_comp,
    A.commuting σ,A.imaginary σ,A.read σ⟩

end Coefficient
end OpenLoop
end
