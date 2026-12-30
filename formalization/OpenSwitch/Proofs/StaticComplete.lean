module

public import OpenSwitch.Proofs.NetworkTime
public import OpenSwitch.Proofs.NetworkSpectrum
public import OpenSwitch.Proofs.StaticMembership
public import OpenSwitch.Proofs.PolyCompose

/-!
Transfer the strict polynomial reduction to both the unrestricted and Metzler static languages.

Membership uses an annihilating product of linear factors. For hardness we first construct a
nonnegative quartic, then a strict test of degree at most ten. The signed simplex
representation has eleven positions. Its extra coefficient edge closes a cycle of length
twelve. All these degrees are independent of the input, so the tables may be written out
explicitly.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace StrictReal
open Timed


theorem static_hard (D : Problem) (h : ∀ m d L, MetzlerMinusOne m d L → D m d L) :
    Karp ETR (domain D) (restricted D constantProblem) := by
  obtain ⟨P,hp,he⟩ := strict_reduction
  have hm : Works write fun w => slots (P w) := ((Works.const 2).mul hp.wt).succ
  have hs : ∀ w, 0 < slots (P w) := fun w => Nat.succ_pos _
  have hd : ∀ w, 0 < order (slots (P w)) := fun w => Nat.succ_pos _
  have ht := network_time hm hs hp
  refine ⟨_,ht.encode.poly,fun w => ?_⟩
  have hu := h _ _ _ (network_metzler (m:=slots (P w)) (P w))
  simp only [domain,restricted,language_encode _ _ (hs w) (hd w),hu,true_and,
    constantProblem,network_iff (he w).1]
  exact (he w).2

theorem complete (D : Problem) (h : ∀ m d L, MetzlerMinusOne m d L → D m d L)
    (k : Karp (restricted D constantProblem) Sentence ETR) :
    ERComplete (domain D) (restricted D constantProblem) := by
  have ht := static_hard D h
  refine ⟨?_,k,ht,fun _ h => karp_trans h ht⟩
  rintro w ⟨m,d,L,hm,hd,hw,hD,_⟩
  exact ⟨m,d,L,hm,hd,hw,hD⟩

theorem general : ERComplete (domain (fun _ _ _ => True)) (language constantProblem) := by
  have hm : Karp (restricted (fun _ _ _ => True) constantProblem) Sentence ETR := by
    simpa only [restricted,true_and] using memberStatic
  simpa only [restricted,true_and] using complete _ (fun _ _ _ _ => trivial) hm

theorem structured : ERComplete (domain MetzlerMinusOne) (restricted MetzlerMinusOne constantProblem) :=
  complete _ (fun _ _ _ h => h) memberMetzler

end StrictReal
end OpenLoop
end
