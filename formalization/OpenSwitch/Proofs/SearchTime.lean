module

public import OpenSwitch.Proofs.PointTime

/-!
Prove polynomial running time for the recursive open-set search at each fixed dimension.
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


variable {ι : Type} {c : ι → Bits} {b a k : ι → ℕ}

theorem descend_time {F : ι → Vec (n+1) → ℝ} {V : ι → Set (Vec (n+1))}
    (h : FamilyTime c F) (v : RegionTime c V)
    (hb : Works c b) (ha : Works c a) (hk : Works c k) (hl : ∀ i, Regular (b i) (F i)) :
    RegionTime c fun i => descend (b i+2) (a i) (k i) (F i) (V i) := by
  have hu := hb.add (Works.const 2)
  have hp : FamilyTime c fun i => project (b i+2) (a i) (k i) (F i) :=
    h.projected hu ha hk
  intro κ d r y hd hy
  have hf : FamilyTime d fun i => F (r i) := h.along r hd
  have hz : Evaluates d fun i => fiber (F (r i)) (y i) := hf.vertical hy
  have ht := trials_time (f:=fun i => fiber (F (r i)) (y i))
    (hu.along r hd) (ha.along r hd) hz (fun i => (hl (r i)).fiberLine (y i))
  refine (hp.domain r y hd hy).and (test_choices
    (Q:=fun i t => liftPoint t (y i) ∈ V (r i)) ht ?_)
  intro e he hx
  exact v (r ∘ Sigma.fst) _ (he.trans (hd.sub Sigma.fst))
    ((hy.along Sigma.fst he).lift (Known.rat hx))

theorem search_time {F : ι → Vec n → ℝ} {V : ι → Set (Vec n)}
    (hb : Works c b) (hf : FamilyTime c F) (hv : RegionTime c V)
    (hl : ∀ i, Regular (b i) (F i)) : Tests c fun i => search n (b i) (F i) (V i) := by
  induction n generalizing ι with
  | zero => exact hv id _ (Fast.self c) PointTime.zero
  | succ n ih =>
    simp only [search]
    refine Tests.anyFin (hb.add (Works.const 2)).succ ?_
    intro d hd ha
    have h₁ : FamilyTime d fun z => F z.1 := hf.along Sigma.fst hd
    have v₁ : RegionTime d fun z => V z.1 := hv.along Sigma.fst hd
    have hu := hb.along Sigma.fst hd
    refine Tests.anyFin (dist_time (hu.add (Works.const 2))).succ ?_
    intro e he hk
    have h₂ : FamilyTime e fun z => F z.1.1 := h₁.along Sigma.fst he
    have v₂ : RegionTime e fun z => V z.1.1 := v₁.along Sigma.fst he
    have hw := hu.along Sigma.fst he
    have hw₂ := hw.add (Works.const 2)
    have ha' := ha.along Sigma.fst he
    refine ih (proj_time hw₂) ?_ ?_ ?_
    · exact h₂.projected hw₂ ha' hk
    · exact descend_time (c:=e) (F:=fun z => F z.1.1) (V:=fun z => V z.1.1)
        (b:=fun z => b z.1.1) (a:=fun z => z.1.2.val) (k:=fun z => z.2.val)
        (@h₂) (@v₂) hw ha' hk (fun z => hl z.1.1)
    · exact fun z => (hl z.1.1).projected (Nat.le_of_lt_succ z.1.2.isLt) z.2

theorem feasibility {F : ι → Vec n → ℝ} {V : ι → Set (Vec n)}
    (hb : Works c b) (hf : FamilyTime c F) (hv : RegionTime c V)
    (hl : ∀ i, Regular (b i) (F i)) (hr : ∀ i, Region (F i) (V i)) :
    Tests c fun i => (V i).Nonempty :=
  (search_time hb hf hv hl).iff fun i => search_iff (hl i) (hr i)

end Decision
end OpenLoop
end
