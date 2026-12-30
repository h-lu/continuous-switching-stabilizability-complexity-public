module

public import OpenSwitch.Proofs.SignSource

/-!
Pad to a fixed number of projections by reindexing, preserving all word tests and cyclicity.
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

theorem reindex_mix (r : Fin n → Fin m) (L : Family m d) {p : Vec n} (hp : Simplex p) :
    InHull L (mix (fun i => L (r i)) p) :=
  (convex_hull L).sum_mem (fun i _ => hp.1 i) hp.2 fun i _ => allowed_index L .hull (r i)

theorem disc_map (r : Fin n → Fin m) (P : Table m d) (w : List (Fin n)) :
    discrete P (w.map r) = discrete (fun i => P (r i)) w := by
  induction w <;> simp_all

namespace SignFamily
variable (F : SignFamily)

def index (e : ℕ) (i : Fin F.K) : Fin (F.h e) :=
  if h : i.val < F.h e then ⟨i.val,h⟩ else (F.C e).root
def embed (e : ℕ) (i : Fin (F.h e)) : Fin F.K := i.castLE (F.width e)
def P (e : ℕ) : Table F.K 5 := fun i => projections (F.C e) (F.index e i)
abbrev z (e : ℕ) := rootColumn (F.C e)
abbrev a (e : ℕ) := priorColumn (F.C e)
abbrev g (e : ℕ) := signs (F.C e) (F.δ e) false
abbrev f (e : ℕ) := signs (F.C e) (F.δ e) true

@[simp] theorem index_embed (e) (i : Fin (F.h e)) : F.index e (F.embed e i)=i := by
  simp [index,embed,i.isLt]

theorem pos : 0 < F.K := (Nat.zero_lt_of_lt (F.C 0).root.isLt).trans_le (F.width 0)
theorem proj (e) (i) : Projection 3 (F.P e i) := ordinary (F.jumps e) _
theorem idem (e) (i) : F.P e i * F.P e i = F.P e i := (F.proj e i).1

theorem root_map (e) : (F.P e (F.embed e (F.C e).root)).mulVec (F.a e) = F.z e := by
  rw [P,index_embed]; exact (F.data e).poly.2.2.2.2.1

theorem down (e) (w : List (Fin F.K)) :
    discrete (F.P e) w = discrete (projections (F.C e)) (w.map (F.index e)) :=
  (disc_map (F.index e) (projections (F.C e)) w).symm

theorem up (e) (w : List (Fin (F.h e))) :
    discrete (F.P e) (w.map (F.embed e)) = discrete (projections (F.C e)) w := by
  rw [down,List.map_map,show F.index e ∘ F.embed e = id by ext; simp,List.map_id]

theorem reject {e} (hh : ¬ Halt e) (w : List (Fin F.K)) :
    0 ≤ evalQ (F.P e) (F.z e) (F.g e) w ∧ 1 ≤ evalQ (F.P e) (F.a e) (F.f e) w := by
  simp only [evalQ,down]
  exact (F.test e).2.2.2.1 hh _

theorem accept {e} (hh : Halt e) :
    ∃ w, evalQ (F.P e) (F.z e) (F.g e) w < 0 ∧ evalQ (F.P e) (F.z e) (F.f e) w < 0 := by
  obtain ⟨w,hw⟩ := (F.test e).2.2.2.2.1 hh
  exact ⟨w.map (F.embed e),by rw [evalQ,evalQ,up]; exact hw⟩

theorem powers (e) (p) (hp : Simplex p) (k : ℕ) :
    0 ≤ gain (asReal (F.g e)) (mix (realize (F.P e)) p ^ k) (asReal (F.z e)) := by
  obtain ⟨q,hq,h⟩ := reindex_mix (F.index e) (realize (projections (F.C e))) hp
  change mix (realize (F.P e)) p = _ at h
  rw [h]
  exact (F.test e).2.2.2.2.2.1 q hq k

theorem cyclic (e) {v l} (h : OrbitsSpan (F.C e) v l) :
    CyclicCol (realize (F.P e)) (asReal v) ∧ CyclicRow (realize (F.P e)) (asReal l) := by
  obtain ⟨hu,hv⟩ := span_iff.mp h
  constructor
  · intro S hs
    exact hu S fun i => by simpa only [realize,P,index_embed] using hs (F.embed e i)
  · intro S hs
    exact hv S fun i => by simpa only [realize,P,index_embed] using hs (F.embed e i)

end SignFamily

end PolyCircuit
end OpenLoop
end
