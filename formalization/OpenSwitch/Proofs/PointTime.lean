module

public import OpenSwitch.Proofs.SampleTime
public import OpenSwitch.Proofs.FiniteTime

/-!
Evaluate fibers, projections and lifted sample points with exact polynomial-time rational data.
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


variable {ι κ : Type} {c : ι → Bits} {e : κ → Bits}

def PointTime (c : ι → Bits) (x : ι → Vec n) := ∀ j, Known c fun i => x i j

def FamilyTime (c : ι → Bits) (F : ι → Vec n → ℝ) :=
  ∀ {κ : Type} {e : κ → Bits} (r : κ → ι) (x : κ → Vec n), Fast e (fun i => c (r i)) →
    PointTime e x → Known e (fun i => F (r i) (x i))

def RegionTime (c : ι → Bits) (V : ι → Set (Vec n)) :=
  ∀ {κ : Type} {e : κ → Bits} (r : κ → ι) (x : κ → Vec n), Fast e (fun i => c (r i)) →
    PointTime e x → Tests e (fun i => x i ∈ V (r i))

theorem PointTime.zero : PointTime c (fun _ => (0:Vec n)) := fun _ => Known.zero
theorem PointTime.along {x : ι → Vec n} (h : PointTime c x) (r : κ → ι)
    (he : Fast e (fun i => c (r i))) : PointTime e (fun i => x (r i)) :=
  fun j => (h j).along r he

theorem PointTime.lift {x : ι → Vec n} (h : PointTime c x) {t : ι → ℝ} (ht : Known c t) :
    PointTime c fun i => liftPoint (t i) (x i) := by
  intro j
  cases j using Fin.cases with
  | zero => simpa only [lift_zero]
  | succ j => simpa only [lift_succ] using h j

theorem PointTime.in_box {x : ι → Vec n} (h : PointTime c x) :
    Tests c fun i => box (x i) :=
  Tests.forFinite fun j => (Known.zero.lt (h j)).and ((h j).lt Known.one)

theorem FamilyTime.along {F : ι → Vec n → ℝ} (h : FamilyTime c F) (r : κ → ι)
    (he : Fast e (fun i => c (r i))) : FamilyTime e fun i => F (r i) :=
  fun s _ hd hx => h (r ∘ s) _ (hd.trans (he.sub s)) hx

theorem RegionTime.along {V : ι → Set (Vec n)} (h : RegionTime c V) (r : κ → ι)
    (he : Fast e (fun i => c (r i))) : RegionTime e fun i => V (r i) :=
  fun s _ hd hx => h (r ∘ s) _ (hd.trans (he.sub s)) hx

theorem FamilyTime.domain {F : ι → Vec n → ℝ} (h : FamilyTime c F) :
    RegionTime c fun i => domainOf (F i) :=
  fun r x hd hx => hx.in_box.and ((h r x hd hx).same Known.zero).not

variable {F : ι → Vec (n+1) → ℝ} {b a k : ι → ℕ}

theorem FamilyTime.vertical (h : FamilyTime c F) {y : ι → Vec n} (hy : PointTime c y) :
    Evaluates c fun i => fiber (F i) (y i) := by
  intro κ d r x hd hx
  have hu := (hy.along r hd).lift hx
  exact (hx.mul (Known.one.sub hx)).mul (h r _ hd hu)

theorem FamilyTime.projected (h : FamilyTime c F) (hb : Works c b)
    (ha : Works c a) (hk : Works c k) :
    FamilyTime c fun i => project (b i) (a i) (k i) (F i) := by
  intro κ d r y hd hy
  have hb' : FamilyTime d fun i => F (r i) := h.along r hd
  have hv : Evaluates d fun i => fiber (F (r i)) (y i) := hb'.vertical hy
  exact Known.take (F:=fun i => distanceTest (a (r i)) (fiber (F (r i)) (y i)))
    ((dist_time hb).along r hd) (hk.along r hd) (hv.distance (ha.along r hd))

theorem test_choices {Q : ι → ℚ → Prop} {l : ι → List ℚ} (hl : Works c l)
    (h : ∀ (d : Stage (fun i => (l i).length) → Bits), Fast d (fun z => c z.1) →
      Works d (fun z => (l z.1).get z.2) → Tests d (fun z => Q z.1 ((l z.1).get z.2))) :
    Tests c fun i => ∃ x ∈ l i, Q i x := by
  refine (Tests.anyFin (P:=fun i j => Q i ((l i).get j)) hl.length
    (fun d hd hj => h d hd ((hl.along Sigma.fst hd).get hj fun z => z.2.isLt))).iff fun i => ?_
  constructor
  · exact fun ⟨j,hj⟩ => ⟨_,List.get_mem _ j,hj⟩
  · rintro ⟨x,hx,hx'⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨j,hx'⟩

end Decision
end OpenLoop
end
