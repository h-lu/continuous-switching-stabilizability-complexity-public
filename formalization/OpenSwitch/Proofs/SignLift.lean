module

public import OpenSwitch.Proofs.LiftCyclic
public import OpenSwitch.Proofs.FiveCone

/-!
Prove cyclicity, spectral structure and Lie generation for the sign readouts and their positive
lift.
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

open Lift

theorem idem_real_le {A : Mat d} (ha : A*A=A) {z : ℂ} (hz : z ∈ eig A) : z.re ≤ 1 := by
  obtain ⟨x,hx,hx'⟩ := eig_iff.mp hz
  have he : (z*z) • x = z • x := by
    calc
      _ = (complexify A).mulVec ((complexify A).mulVec x) := by
        rw [hx',Matrix.mulVec_smul,hx',mul_smul]
      _ = _ := by rw [Matrix.mulVec_mulVec,← map_mul,ha,hx']
  rcases mul_eq_zero.mp (show z*(z-1)=0 by rw [mul_sub,smul_left_injective _ hx he,mul_one,sub_self])
    with h|h
  · simp [h]
  · simp [sub_eq_zero.mp h]

variable {P : Table m d} {v g : QVec d} {η : ℚ} {a : ℕ}

theorem lift_structure (hm : 0 < m) (hi : ∀ i, P i * P i = P i)
    (ha : 1 < a) (hb : 0 < η) (hg : pairQ g v = 0)
    (hu : CyclicCol (realize P) (asReal v)) (hf : CyclicRow (realize P) (asReal g))
    (hl : PositiveLift P a η v g) :
    let B := realize (liftTable P a η v g)
    FullLie B ∧ Irreducible B ∧ CriticalMetzler B ∧ ∀ i, IntegralDiagonal (B i) := by
  have hp : ∀ i, realize P i * realize P i = realize P i := fun i => Hold.real_idem (hi i)
  obtain ⟨h₁,h₂⟩ := lift_lie hm hp ha hb hg hu hf
  refine ⟨h₁,h₂,fun i => ⟨hl.2.2.1 i,?_⟩,fun i => ?_⟩
  · rw [lift_eq,(pair d).abscissa_eq]
    cases i using Fin.lastCases with
    | last => rw [append_last]; exact back_critical (normalized hg η)
    | cast i =>
      rw [append_cast]
      exact aux_bound fun _ hz => (idem_real_le (hp i) hz).trans (by exact_mod_cast ha.le)
  · rw [lift_eq]
    apply IntegralDiagonal.conjugate (pair d)
    cases i using Fin.lastCases with
    | last =>
      rw [append_last,back,one_smul]
      exact IntegralDiagonal.damped (outer_idem (normalized hg η))
    | cast i => rw [append_cast]; exact aux_integral (hp i) a

theorem positive_exists (P : Table m d) (v g : QVec d) :
    ∃ a η, 1 < a ∧ 0 < η ∧ PositiveLift P a η v g := by
  obtain ⟨a,η,ha,hη,hh⟩ := uniform_lift P v (B := 1+∑ i, |g i|) (by positivity)
  refine ⟨a+1,η,by omega,hη,hh _ _ (Nat.le_succ _) hη le_rfl _ (fun i => ?_)⟩
  exact (Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem sign_lie {h e : ℕ} {C : Circuit n h} {δ : ℚ}
    (hc : JumpBounds C 1) (hs : SignTest C δ e) : SignLie C δ := by
  obtain ⟨hg,hf,_,_,_,_,ho,hr⟩ := hs
  obtain ⟨hl,hi⟩ := gap_lie hr hf
  obtain ⟨a,η,ha,hη,hp⟩ := positive_exists (projections C) (rootColumn C) (signs C δ false)
  exact ⟨hl,hi,a,η,ha,hη,hp,lift_structure (Nat.zero_lt_of_lt C.root.isLt)
    (fun i => (ordinary hc i).1) ha hη hg (span_iff.mp ho).1 (span_iff.mp ho).2 hp⟩

end PolyCircuit
end OpenLoop
end
