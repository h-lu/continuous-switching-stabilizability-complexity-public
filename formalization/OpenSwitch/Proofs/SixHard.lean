module

public import OpenSwitch.Proofs.SignEffective
public import OpenSwitch.Proofs.SixFlows
public import OpenSwitch.Proofs.SixDomain
public import OpenSwitch.Proofs.FindLift

/-!
Combine the effective lift, six-dimensional structure and completeness of the reduction.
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

namespace SignFamily
variable (F : SignFamily)

def six (e : ℕ) : Table (F.K+1) 6 := Lift.prepared (F.P e,F.z e,F.g e)

theorem six_effective : EffectiveTable F.six := by
  have hp := Calc.comp_fn F.proj_comp
  exact Calc.effective_of_comp (Lift.prepared_comp.comp (hp.pair (F.z_comp.pair F.g_comp)))

theorem six_spec (e : ℕ) :
    let L := realize (F.six e)
    (CriticalMetzler L ∧ ∀ i, IntegralDiagonal (L i)) ∧ FullLie L ∧ Irreducible L ∧
      ¬ Static L ∧ Hold.TimesCorrect L e := by
  obtain ⟨ha,hη,hp⟩ := Lift.choice_ok (F.P e) (F.z e) (F.g e)
  have hg := (F.test e).1
  obtain ⟨hu,hf⟩ := F.cyclic e (F.test e).2.2.2.2.2.2.1
  obtain ⟨hl,hi,hmet⟩ := lift_structure F.pos (F.idem e) ha hη hg hu hf hp
  refine ⟨hmet,hl,hi,Hold.six_nonstatic F.pos hg (F.powers e),
    Hold.six_times (F.idem e) hg hη hp ?_ (fun hh l => (F.reject hh l).1)⟩
  intro hh
  obtain ⟨l,h,_⟩ := F.accept hh
  exact ⟨l,h⟩

theorem six_low : LowReduction F.six := ⟨F.six_effective,fun e => (F.six_spec e).2⟩

end SignFamily

theorem six_source :
    CompleteNat Halt ∧
      ∃ (m : ℕ) (T : ℕ → Table m 6), 0 < m ∧
        SixStructure T ∧ LowReduction T ∧ AllClocksComplete m 6 ∧
        ∀ c, ValidClock c → EffectiveClock c → ∀ u,
          SigmaComplete (domain (SixMetzler m)) (restricted (SixMetzler m) (switching u c)) := by
  obtain ⟨F⟩ := has_family
  have hs : SixStructure F.six := fun e => (F.six_spec e).1
  exact ⟨halt_complete,_,F.six,Nat.succ_pos _,hs,F.six_low,
    low_complete (Nat.succ_pos _) (by decide) F.six_low,Calc.six_complete (Nat.succ_pos _) hs F.six_low⟩

end PolyCircuit
end OpenLoop
end
