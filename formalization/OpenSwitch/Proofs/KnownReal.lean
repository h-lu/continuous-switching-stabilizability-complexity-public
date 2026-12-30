module

public import OpenSwitch.Proofs.VanderCoeff

/-!
Track exact rational representatives of real quantities and the polynomial cost of computing
them.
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


/-- Exact rational values, with a bit-time bound, indexed by valid inputs. -/
def Known {ι : Type} (c : ι → Bits) (f : ι → ℝ) :=
  ∃ q : ι → ℚ, Works c q ∧ ∀ i, (q i:ℝ) = f i

def rational (x : ℝ) := if h : ∃ q : ℚ, (q:ℝ) = x then h.choose else 0
@[simp] theorem rational_cast (q : ℚ) : rational q = q := by
  have h : ∃ r : ℚ, (r:ℝ) = (q:ℝ) := ⟨q,rfl⟩
  rw [rational,dite_eq_left h]
  exact Rat.cast_injective h.choose_spec

variable {ι κ : Type} {c : ι → Bits} {f g : ι → ℝ} {u : ι → ℕ}

namespace Known
theorem eq (h : Known c f) (he : ∀ i, f i = g i) : Known c g := funext he ▸ h
theorem subIndex (h : Known c f) (r : κ → ι) :
    Known (fun i => c (r i)) (fun i => f (r i)) :=
  let ⟨_,hq,e⟩ := h
  ⟨_,hq.sub r,fun _ => e _⟩
theorem along (h : Known c f) (r : κ → ι) {d : κ → Bits} (hd : Fast d (fun j => c (r j))) :
    Known d (fun i => f (r i)) :=
  let ⟨_,hq,e⟩ := h
  ⟨_,hq.along r hd,fun _ => e _⟩
theorem cast (h : Known c f) (i : ι) : (rational (f i) : ℝ) = f i := by
  obtain ⟨q,_,e⟩ := h
  rw [← e,rational_cast]
theorem work (h : Known c f) : Works c fun i => rational (f i) :=
  let ⟨_,h,e⟩ := h
  h.eq fun _ => by rw [← e,rational_cast]
theorem rat {q : ι → ℚ} (h : Works c q) : Known c fun i => (q i:ℝ) := ⟨q,h,fun _ => rfl⟩
theorem nat (h : Works c u) : Known c fun i => (u i:ℝ) :=
  ⟨_,Works.natRat h.bin,fun i => by simp⟩
theorem zero : Known c fun _ => 0 := ⟨_,Works.const 0,by simp⟩
theorem one : Known c fun _ => 1 := ⟨_,Works.const 1,by simp⟩
theorem add (h : Known c f) (l : Known c g) : Known c fun i => f i + g i :=
  ⟨_,h.work.qadd l.work,by simp [h.cast,l.cast]⟩
theorem neg (h : Known c f) : Known c fun i => -f i :=
  ⟨_,h.work.qneg,by simp [h.cast]⟩
theorem sub (h : Known c f) (l : Known c g) : Known c fun i => f i - g i :=
  ⟨_,h.work.qsub l.work,by simp [h.cast,l.cast]⟩
theorem mul (h : Known c f) (l : Known c g) : Known c fun i => f i * g i :=
  ⟨_,h.work.qmul l.work,by simp [h.cast,l.cast]⟩
theorem div (h : Known c f) (l : Known c g) : Known c fun i => f i / g i :=
  ⟨_,h.work.qdiv l.work,by simp [h.cast,l.cast]⟩
theorem pow (h : Known c f) (l : Works c u) : Known c fun i => f i ^ (u i) :=
  ⟨_,power_time h.work l,by simp [h.cast]⟩
theorem lt (h : Known c f) (l : Known c g) : Tests c fun i => f i < g i :=
  (h.work.qlt l.work).iff fun i => by rw [← Rat.cast_lt (K:=ℝ),h.cast,l.cast]
theorem le (h : Known c f) (l : Known c g) : Tests c fun i => f i ≤ g i :=
  (l.lt h).not.iff fun _ => not_lt
theorem same (h : Known c f) (l : Known c g) : Tests c fun i => f i = g i :=
  ((h.le l).and (l.le h)).iff fun _ => le_antisymm_iff.symm
theorem ite {P : ι → Prop} [∀ i, Decidable (P i)] (ht : Tests c P)
    (h : Known c f) (l : Known c g) : Known c fun i => if P i then f i else g i :=
  ⟨_,ht.ite h.work l.work,fun i => by by_cases a : P i <;> simp [a,h.cast,l.cast]⟩

variable {F : ∀ i, Fin (u i) → ℝ}
theorem sum (h : Works c u)
    (e : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Known d (fun z => F z.1 z.2)) :
    Known c fun i => ∑ j, F i j := by
  have hx := e _ (stageBase c u).1 (stageBase c u).2
  refine ⟨_,h.qsumFin (F:=fun i j => rational (F i j)) fun d hd hj => (e d hd hj).work,?_⟩
  intro i; rw [Rat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => hx.cast ⟨i,j⟩

theorem prod (h : Works c u)
    (e : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Known d (fun z => F z.1 z.2)) :
    Known c fun i => ∏ j, F i j := by
  have hx := e _ (stageBase c u).1 (stageBase c u).2
  refine ⟨_,h.qprodFin (F:=fun i j => rational (F i j)) fun d hd hj => (e d hd hj).work,?_⟩
  intro i; rw [Rat.cast_prod]
  exact Finset.prod_congr rfl fun j _ => hx.cast ⟨i,j⟩
end Known

end Decision
end OpenLoop
end
