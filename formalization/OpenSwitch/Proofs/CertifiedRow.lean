module

public import OpenSwitch.Proofs.VariableRow
public import OpenSwitch.Proofs.ResidualCoefficient
public import OpenSwitch.Proofs.Rounding
public import OpenSwitch.Proofs.Universal
/-! Extracting the sign distinction with arbitrarily long total duration. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Coefficient

theorem sign_instance :
    ∃ (m d : ℕ) (L : Table m d) (v : QVec d) (f : ℕ → QVec d),
      0 < m ∧ 0 < d ∧ EffectiveVector f ∧ Commuting (realize L) ∧
      (∀ i, ∀ z ∈ eig (realize L i), z.re = 0) ∧
      ∀ e, pairQ (f e) v = 0 ∧
        (Halt e → ∀ c, ValidClock c → ContinuousClock c →
          ∃ w, Legal (realize L) .listed .free w ∧ Duration c (elapsed w) ∧
            gain (asReal (f e)) (endpoint w) (asReal v) < 0) ∧
        (¬ Halt e → ∀ w, Legal (realize L) .listed .free w →
            0 ≤ gain (asReal (f e)) (endpoint w) (asReal v)) := by
  obtain ⟨q,P,hP⟩ := Source.universal
  obtain ⟨d,L,v,f,hd,hf,hL,hσ,h⟩ := coefficients P
  refine ⟨_,d,L,v,f,Nat.succ_pos _,hd,hf,hL,hσ,fun e => ⟨(h e).1,?_,?_⟩⟩
  · intro he c hc hcc
    obtain ⟨x,y,hxy,hz⟩ := Rounding.positive_zero (family P) ((hP e).mp he)
    obtain ⟨s,hs,hs'⟩ := Duration.exists_gt hc 0
    let t : Vec ((q+1)+(q+1)+1) := Fin.cons s (Fin.append x y)
    have ht (i) : 0 ≤ t i := by
      cases i using Fin.cases with
      | zero => exact hs.le
      | succ j =>
        change 0 ≤ Fin.append x y j
        cases j using Fin.addCases with
        | left k => exact (Fin.append_left x y k).symm ▸ (hxy k).1.le
        | right k => exact (Fin.append_right x y k).symm ▸ (hxy k).2.le
    obtain ⟨w,hw,hw',hw''⟩ := holds_for_weights (realize L) t ht Finset.univ
    refine ⟨w,hw,duration_mono hcc hs' ?_,?_⟩
    · rw [hw']
      exact Finset.single_le_sum (f := t) (fun i _ => ht i) (Finset.mem_univ 0)
    · rw [hL.compress hw,hw'']
      change gain _ (NormedSpace.exp (mix (realize L) t)) _ < _
      rw [(h e).2 s x y hs.le fun i => ⟨(hxy i).1.le,(hxy i).2.le⟩,hz]
      simpa using hs
  · intro he w hw
    obtain ⟨t,ht,hw'⟩ := hL.weights hw
    let x := t ∘ xIdx
    let y := t ∘ yIdx
    have hxy : ∀ i, 0 ≤ x i ∧ 0 ≤ y i := fun i => ⟨ht _,ht _⟩
    have ht' : t = Fin.cons (t 0) (Fin.append x y) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [Fin.cons_succ]
        cases j using Fin.addCases with
        | left k => exact (Fin.append_left x y k).symm
        | right k => exact (Fin.append_right x y k).symm
    have hn : 1 ≤ residual (deg P) (specializeAt P e) x y := by
      by_contra! hh
      exact he ((hP e).mpr ((Rounding.exact_test (family P) _).mpr ⟨x,y,hxy,hh⟩))
    rw [hw',ht',(h e).2 _ _ _ (ht 0) hxy]
    exact mul_nonneg (ht _) (sub_nonneg.mpr hn)

end Coefficient
end OpenLoop
end
