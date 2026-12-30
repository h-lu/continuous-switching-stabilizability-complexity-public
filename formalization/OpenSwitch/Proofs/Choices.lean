module

public import OpenSwitch.Proofs.FiniteTime

/-!
Uniform access to finite alternatives and their indices in the polynomial-time model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β : Type} {c : ι → Bits} {x : ι → α} {y : ι → β}

def Choices (c : ι → Bits) (x : ι → α) := ∀ a, Tests c fun i => x i = a

theorem Choices.const (a : α) : Choices c fun _ => a := fun _ => Tests.const _
theorem Choices.along (h : Choices c x) (r : κ → ι) {d : κ → Bits} (hc : Fast d (fun k => c (r k))) :
    Choices d fun k => x (r k) := fun a => (h a).along r hc
theorem Choices.sub (h : Choices c x) (r : κ → ι) :
    Choices (fun k => c (r k)) (fun k => x (r k)) := fun a => (h a).sub r
theorem Choices.map [Finite α] (h : Choices c x) (f : α → β) :
    Choices c fun i => f (x i) :=
  fun a => Tests.byFinite (P := fun _ b => f b = a) h (fun _ => Tests.const _)
theorem Choices.pair (hx : Choices c x) (hy : Choices c y) :
    Choices c fun i => (x i,y i) :=
  fun a => ((hx a.1).and (hy a.2)).iff fun _ => by simp [Prod.ext_iff]

theorem Choices.pi [Finite α] {f : ι → α → β}
    (h : ∀ a, Choices c fun i => f i a) : Choices c f :=
  fun g => (Tests.forFinite (P := fun i a => f i a = g a) (fun a => h a (g a))).iff
    fun _ => funext_iff.symm

theorem Choices.ofBool {b : ι → Bool} (h : Tests c fun i => b i = true) : Choices c b :=
  fun a => (h.dec.sameBit (Works.const a)).iff fun _ => by simp
theorem Choices.bool {b : ι → Bool} (h : Choices c b) : Works c b :=
  (h true).dec.eq fun _ => by simp

def index [Finite α] (a : α) : ℕ := by
  let := Fintype.ofFinite α
  exact (Fintype.equivFin α a).val

theorem idx_inj [Finite α] : Function.Injective (index (α := α)) := by
  let := Fintype.ofFinite α
  exact fun _ _ h => (Fintype.equivFin α).injective (Fin.ext h)

theorem idx_lt [Finite α] (a : α) : index a < Nat.card α := by
  let := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact Fin.isLt (Fintype.equivFin α a)

theorem Choices.idx [Finite α] (h : Choices c x) : Works c fun i => index (x i) := by
  refine (Works.const (Nat.card α)).recover _ (fun _ => idx_lt _) ?_
  intro d hd hj
  exact Tests.byFinite (P := fun i a => i.2.val = index a)
    (h.along Sigma.fst hd) fun a => hj.same (Works.const _)

theorem Choices.ofIdx [Finite α] (h : Works c fun i => index (x i)) : Choices c x :=
  fun a => (h.same (Works.const (index a))).iff fun _ => idx_inj.eq_iff

end OpenLoop.Timed
end
