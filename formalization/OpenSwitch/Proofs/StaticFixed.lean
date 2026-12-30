module

public import OpenSwitch.Proofs.FewModes
public import OpenSwitch.Proofs.TensorTime

/-!
Decide fixed mode count by open search and fixed order by a bounded enumeration of mode tuples.

For fixed mode count the depth of the open-set search is fixed, even when the matrix order
varies. For fixed order, enumerate every tuple of d²+1 indices, allowing repetitions. This
covers the small convex representations and has polynomial cost in the number of modes.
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


def choice (m r : ℕ) (z : Fin (m^r)) : Fin r → Fin m := finFunctionFinEquiv.symm z

theorem static_list (L : Table m d) (hm : 0 < m) :
    (∃ z : Fin (m^modeBound d), Static (realize (L ∘ choice m (modeBound d) z))) ↔
    Static (realize L) := by
  rw [few_modes hm]
  constructor
  · rintro ⟨z,hz⟩; exact ⟨_,hz⟩
  · rintro ⟨r,hr⟩
    exact ⟨finFunctionFinEquiv r,by rw [choice,Equiv.symm_apply_apply]; exact hr⟩

variable {ι : Type} {c : ι → Bits} {u : ι → ℕ} {L : ∀ i, Table (u i) d}

theorem selection_time (h : TableTime c (d:=fun _ => d) L) {r : ℕ}
    {z : ∀ i, Fin (u i^r)} (hz : Works c fun i => (z i).val) :
    TableTime c (m:=fun _ => r) (d:=fun _ => d) fun i => L i ∘ choice (u i) r (z i) := by
  refine TableTime.make (Works.const _) h.dim ?_
  intro κ e s x y w he hx hy hw
  have hu := h.along s he
  have hj := ((hz.along s he).div (StrictReal.pow_time hu.modes hx r (fun i => (x i).isLt.le))).mod
    hu.modes
  exact hu.cell (a:=fun i => choice (u (s i)) r (z (s i)) (x i)) (b:=y) (e:=w) hj hy hw

theorem order_time (h : TableTime c (d:=fun _ => d) L) (hm : ∀ i, 0 < u i) :
    Tests c fun i => Static (realize (L i)) := by
  have hu := StrictReal.pow_time h.modes (Works.const (modeBound d)) (modeBound d) (fun _ => le_rfl)
  refine (Tests.anyFin (P:=fun i z => Static (realize (L i ∘ choice (u i) (modeBound d) z))) hu
    ?_).iff fun i => static_list _ (hm i)
  intro e he hz
  exact static_time (selection_time (h.along Sigma.fst he) (z:=Sigma.snd) hz)
    (Nat.succ_pos _)

theorem fixed_modes (P : Problem) (M : ℕ)
    (h : ∀ {ι : Type} {c : ι → Bits} {d : ι → ℕ} {L : ∀ i, Table M (d i)},
      TableTime c (m:=fun _ => M) L → (0 < M) → (∀ i, 0 < d i) →
      Tests c (fun i => P M (d i) (L i))) :
    Tests write (restricted (fun m _ _ => m = M) P) := by
  have ht {ι : Type} {c : ι → Bits} {m d : ι → ℕ} {L : ∀ i, Table (m i) (d i)}
      (hl : TableTime c L) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (he : ∀ i, m i = M) :
      Tests c (fun i => P (m i) (d i) (L i)) := by
    have hh : m = fun _ => M := funext he
    subst m
    by_cases hp : 0 < M
    · exact h hl hp hd
    · exact (Tests.const False).iff fun i => (hp (hm i)).elim
  refine Tests.language _ ?_
  intro ι c m d L hl hm hd
  exact (hl.modes.same (Works.const M)).guard (ht (hl.sub Subtype.val)
    (fun i => hm _) (fun i => hd _) fun i => i.2)

theorem fixed_m (r : ℕ) : InP (restricted (fun m _ _ => m = r) constantProblem) :=
  (fixed_modes _ _ fun h hm _ => static_time h hm).inP

theorem fixed_d (r : ℕ) : InP (restricted (fun _ d _ => d = r) constantProblem) :=
  (Tests.fixedDim _ _ fun h hm _ => order_time h hm).inP

end Decision
end OpenLoop
end
