module

public import OpenSwitch.Proofs.StrictPolynomial

/-!
Prove a polynomial-time reduction from the frozen existential language to strict tests of
degree at most ten.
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


variable {k l : ℕ} {P Q : SumR ℕ}
theorem Low.sqR (h : Low n P) : Low (n+n) (StrictReal.sqR P) := h.prod h
theorem Low.scl (h : Low n P) (z : ℤ) : Low n (StrictReal.scl z P) := by
  have hc : Low 0 (constR z : SumR ℕ) := by simp [Low,constR]
  simpa only [zero_add,StrictReal.scl] using hc.prod h
theorem Low.diff (h : Low n P) (g : Low n Q) : Low n (diffR P Q) :=
  h.append (g.scl _)
theorem low_column (n i : ℕ) : Low 1 (column n i) := by simp [column,varR,Low]

theorem low_chain (n l : ℕ) : Low 4 (chain n l) := by
  apply Low.append
  · exact (((low_column n 0).scl 2).diff (by simp [constR,Low])).sqR.mono (by decide)
  · intro t ht
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
    have hh := ((low_column n (i+1)).mono (show 1 ≤ 2 by decide)).diff (low_column n i).sqR
    exact hh.sqR t hi

theorem low_coercion (n : ℕ) : Low 6 (coercion n) := by
  intro t ht
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  obtain rfl := List.mem_singleton.mp hi
  simp

theorem low_test (h : Low 4 P) (n k l : ℕ) : Low 10 (test n k l P) := by
  have u := (low_column n k).sqR
  have v := (low_column n l).sqR
  have e := v.prod (low_coercion n)
  have f := u.prod (((h.scl 6).mono (show 4 ≤ 8 by decide)).append e)
  have g := ((low_chain n l).scl 10000).append v.sqR
  exact ((g.mono (show 4 ≤ 10 by decide)).append f).diff (v.mono (by decide))

variable {ι : Type} {c : ι → Bits} {p q r : ι → ℕ} {A : ι → SumR ℕ}

theorem timed_column (h : Works c p) (k : Works c q) :
    Works c fun i => column (p i) (q i) := (h.add k).varR
theorem timed_chain (h : Works c p) (k : Works c q) :
    Works c fun i => chain (p i) (q i) := by
  unfold chain
  refine (((Works.const _).scl (timed_column h (Works.const _))).diffR
    (Works.const _)).sqR.append (k.range.flatMap _ ?_)
  intro d hd hj
  have hp := h.along Sigma.fst hd
  exact ((timed_column hp hj.succ).diffR (timed_column hp hj).sqR).sqR

theorem timed_coercion (h : Works c p) : Works c fun i => coercion (p i) := by
  unfold coercion
  exact h.range.flatMap _ fun _ _ hj =>
    ((Works.const _).pair ((Works.const 6).replicate hj)).singleton

theorem timed_test (h : Works c p) (k : Works c q) (l : Works c r) (a : Works c A) :
    Works c fun i => test (p i) (q i) (r i) (A i) := by
  have u := (timed_column h k).sqR
  have v := (timed_column h l).sqR
  have z := ((Works.const (6:ℤ)).scl a).append (v.prodR (timed_coercion h))
  have w := ((Works.const (10000:ℤ)).scl (timed_chain h l)).append v.sqR
  exact (w.append (u.prodR z)).diffR v

theorem strict_reduction :
    ∃ f : Bits → SumR ℕ, Works write f ∧
      ∀ w, Low 10 (f w) ∧ (ETR w ↔ ∃ x, val (f w) x < 0) := by
  have hu := timedSystem.support.length.succ
  have ht := timedSystem.quartic
  obtain ⟨k,l,hk,hl,he⟩ := lengths hu ht
  refine ⟨_,timed_test hu hk hl ht,fun w => ⟨low_test (degree_net _ (quadraticSystem w)) _ _ _,?_⟩⟩
  exact (system_correct w).symm.trans ((solve_net _).symm.trans
    (test_iff (Nat.succ_pos _) (support_net _) (degree_net _ (quadraticSystem w))
      (positive_net _) (he w)).symm)

end StrictReal
end OpenLoop
end
