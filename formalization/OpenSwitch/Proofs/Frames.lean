module

public import OpenSwitch.Proofs.PolygonColumns

/-!
Check the matching of adjacent frames around the entire polygon, including the root edge.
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

variable {h : ℕ} {P : Preset m n h} {A : Table m 2} {i j k : Fin n} {s : Fin h}

abbrev specialFrame (G : ℕ) : RatMat 2 := Matrix.diagonal ![(G:ℚ),(G:ℚ)⁻¹]

def Compatible (G : ℕ) (E : ℚ) (F : RatMat 2) (e : EdgeSpec m) :=
  (F = 1 ∧ e.destFrame = 1 ∧ e.a = 1 ∧ e.μ = 1) ∨
  (F = 1 ∧ e =
    ⟨G,(G:ℚ)⁻¹,specialFrame G,axisBoost E ![1,0],none,true⟩) ∨
  (F = specialFrame G ∧ e = ⟨G,(G:ℚ)⁻¹,1,axisBoost E ![0,1],none,true⟩)

def Aligned (G : ℕ) (E : ℚ) (F : RatMat 2) : List (EdgeSpec m) → Prop
  | [] => F = 1
  | e::l => Compatible G E F e ∧ Aligned G E e.destFrame l

variable {G : ℕ} {F : RatMat 2} {l r : List (EdgeSpec m)}

theorem Aligned.append (h : Aligned G E F l) (hh : Aligned G E 1 r) :
    Aligned G E F (l++r) := by
  induction l generalizing F with
  | nil => rw [show F = 1 from h]; exact hh
  | cons e l ih => exact ⟨h.1,ih h.2⟩

theorem aligned_all (h : ∀ e ∈ l, e.destFrame = 1 ∧ e.a = 1 ∧ e.μ = 1) :
    Aligned G E 1 l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨he,hl⟩ := List.forall_mem_cons.mp h
    exact ⟨Or.inl ⟨rfl,he⟩,by rw [he.1]; exact ih hl⟩

theorem aligned_half (P : Preset m n h) : Aligned P.G P.E 1 (halfEdges P) := by
  apply Aligned.append
  · apply aligned_all
    intro e he
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
    simp only [letterEdges,List.mem_append,List.mem_singleton,List.mem_map] at hi
    rcases hi with (⟨H,_,rfl⟩|rfl)|⟨H,_,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩
  · exact ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),Or.inr (Or.inr ⟨rfl,rfl⟩),
      Or.inl ⟨rfl,rfl,rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl,rfl⟩,rfl⟩

def previous (F : RatMat 2) (l : List (EdgeSpec m)) (k : ℕ) :=
  if h : 0 < k ∧ k ≤ l.length then (l[k-1]'(by omega)).destFrame else F

theorem Aligned.local (ha : Aligned G E F l) (k : ℕ) (hk : k < l.length) :
    Compatible G E (previous F l k) l[k] := by
  induction l generalizing F k with
  | nil => simp at hk
  | cons e l ih =>
    cases k with
    | zero => simpa [previous] using ha.1
    | succ k =>
      have hk' : k < l.length := by simpa using hk
      have hh := ih ha.2 k hk'
      have he : previous F (e::l) (k+1) = previous e.destFrame l k := by
        rw [previous,previous,dite_eq_left (by simp; omega)]
        cases k with
        | zero => simp
        | succ k => rw [dite_eq_left (by omega)]; simp
      rw [he]
      exact hh

abbrev finalEdge (m : ℕ) (E : ℚ) : EdgeSpec m :=
  ⟨1,1,1,axisBoost E ![-1,0],none,true⟩

theorem schedule (hs : FixedSlots P) : (turn n).map P.edge = halfEdges P ++ halfEdges P := by
  rw [← turn_map]
  exact hs.2.2.2.2.1

theorem root_edge (hs : FixedSlots P) (hi : i.val=0) : P.edge i = finalEdge m P.E := by
  have hp := hs.2.2.2.1
  have hnext : NextVertex P.pre i := by unfold NextVertex; rw [hp,hi,Nat.mod_self]
  have ht := (map_turn_get P.edge hnext).symm
  have hn : ((turn n).map P.edge) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; have := hs.1; omega
  have hh : P.edge i = ((turn n).map P.edge).getLast hn := by
    rw [List.getLast_eq_getElem,ht]
    congr; simp; omega
  rw [hh]
  simp [schedule hs,halfEdges,amplificationEdges,finalEdge]

theorem edge_compatible (hs : FixedSlots P) (he : NextVertex j i) :
    Compatible P.G P.E (P.edge j).destFrame (P.edge i) := by
  have ha := (aligned_half P).append (aligned_half P)
  rw [← schedule hs] at ha
  have hh := ha.local j.val (by simp)
  rw [map_turn_get _ he] at hh
  suffices previous 1 ((turn n).map P.edge) j.val = (P.edge j).destFrame by rwa [this] at hh
  by_cases h : j.val = 0
  · rw [h,root_edge hs h,previous,dite_eq_right (by simp)]
  · have hn : (prev j).val = j.val-1 := by simp [prev,h]
    rw [previous,dite_eq_left (by simp; omega)]
    simpa only [hn] using congrArg EdgeSpec.destFrame (map_turn_get P.edge (prev_next j))

theorem root_unique (hs : FixedSlots P) (hv : (P.vertex s).val=0) : s=P.root := by
  have hu := hs.2.2.2.2.2.1
  have hf (t : Fin h) (ht : (P.vertex t).val = 0) : P.alt t = false := by
    rcases hu t with ha|ha
    · exact ha
    · rw [root_edge hs ht] at ha; contradiction
  have he := hs.2.2.1
  exact (hs.2.2.2.2.2.2 (P.vertex P.root) false (.inl rfl)).unique
    ⟨Fin.ext (hv.trans he.symm),hf _ hv⟩ ⟨rfl,hf _ he⟩

theorem fixed_incidence {C : Circuit n h} (hs : FixedSlots P)
    (hv : C.vertex=P.vertex) (hr : C.root=P.root) (hp : C.pre=P.pre) : Incidence C := by
  rw [Incidence,hv,hr,hp]
  have hh := hs.2.2.2.2.2.2
  refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,fun _ => root_unique hs,?_,?_⟩
  · intro j
    obtain ⟨s,hs,_⟩ := hh j false (.inl rfl)
    exact ⟨s,hs.1⟩
  · intro j
    apply le_trans _ (show Fintype.card Bool ≤ 2 by simp)
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn P.alt (by simp [Set.MapsTo])
    intro s hs' t ht' he
    have ha := (Finset.mem_filter.mp hs').2
    have hb := (Finset.mem_filter.mp ht').2
    have hen := hs.2.2.2.2.2.1 s
    rw [ha] at hen
    exact (hh _ _ hen).unique ⟨ha,rfl⟩ ⟨hb,he.symm⟩

end PolyCircuit
end OpenLoop
end
