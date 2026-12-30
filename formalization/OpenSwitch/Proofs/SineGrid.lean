module

public import OpenSwitch.Proofs.SinePair
/-! Free and sampled switching in the sine example. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Sine

theorem append_eq : sineAux = appendMode (fun _ : Fin 1 => D) (back 1 u f) := by
  rw [← back_eq]
  funext i
  cases i using Fin.lastCases with
  | last => rw [append_last]; rfl
  | cast i => rw [append_cast]; fin_cases i; rfl

theorem grid_D (w : Word 3) (hw : Legal (fun _ : Fin 1 => D) .listed (.grid Real.pi 1) w) :
    ∃ k : ℕ, endpoint w = flow D (k * Real.pi) := by
  induction w with
  | nil => exact ⟨0,by simp⟩
  | cons a w ih =>
    obtain ⟨⟨ha,i,hi⟩,hw'⟩ := legal_cons.mp hw
    obtain ⟨q,_,hq⟩ := ha.2
    obtain ⟨k,hk⟩ := ih hw'
    exact ⟨k+q,by rw [endpoint_cons,hi,hq,hk,← flow_add,Nat.cast_add,add_mul]⟩

theorem grid (w : Word 3) (hw : Legal sineAux .listed (.grid Real.pi 1) w) :
    gain f (endpoint w) u = 1 := by
  rw [append_eq] at hw
  refine return_invariant (fun x => x = 1) ?_ norm_pair one_pos ?_ hw
  · rintro _ _ _ k rfl rfl rfl _ _
    ring
  · intro v hv
    obtain ⟨k,hk⟩ := grid_D v hv
    rw [hk,sample]

theorem sampled : ¬ Stable sinePair .listed (.grid Real.pi 1) := by
  have hc : ValidClock (.grid Real.pi 1) := ⟨Real.pi_pos,le_rfl⟩
  rw [(Lift.pair 2).stable_iff (by decide) hc conjugate]
  exact gain_obstructs (f := f) (u := u) (by decide) hc (fun w hw => (grid w hw).ge)

theorem free :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
      GoodPeriod sinePair .listed .free [(3*Real.pi/2,sinePair 0),(t,sinePair 1)] := by
  let s := 3*Real.pi/2
  have hs : 0 < s := by unfold s; positivity
  have hs' : Real.sin s = -1 := by
    rw [show s = Real.pi/2+Real.pi by unfold s; ring,Real.sin_add_pi,Real.sin_pi_div_two]
  have hg : |gain f (endpoint [(s,D)]) u| < 1 := by
    rw [endpoint_cons,endpoint_nil,one_mul]
    change |gain f (flow D s) u| < 1
    rw [response s hs.le,hs',abs_lt]
    have h : Real.exp (-4*s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    constructor <;> linarith [Real.exp_pos (-4*s)]
  have hw : Legal sineAux .listed .free [(s,D)] :=
    legal_cons.mpr ⟨⟨⟨hs,trivial⟩,0,rfl⟩,legal_nil⟩
  have hc : Allowed sineAux .listed (back 1 u f) := ⟨1,back_eq.symm⟩
  obtain ⟨T,hT,h⟩ := long_free norm_pair one_pos hw hc hg
  refine ⟨T,hT,fun t ht => ?_⟩
  have hp := (Lift.pair 2).good conjugate (h t ht)
  rw [conjugate 0,conjugate 1]
  rw [← back_eq] at hp
  exact hp

end Sine
end OpenLoop
end
