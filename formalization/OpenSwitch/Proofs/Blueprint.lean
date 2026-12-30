module

public import OpenSwitch.Proofs.StrictVertices
public import OpenSwitch.Proofs.Doubles

/-!
Build the cyclic schedule twice, assigning slots to edges and storage maps to vertices.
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

def half (b : Fin m → LetterBlock) (G : ℕ) (E : ℚ) :=
  (List.finRange m).flatMap (fun i => letterEdges i (b i)) ++ amplificationEdges m G E

theorem half_size (b : Fin m → LetterBlock) (G : ℕ) (E : ℚ) :
    4 ≤ (half b G E).length := by simp [half,amplificationEdges]

theorem half_short {b : Fin m → LetterBlock} (hb : ∀ i, blockSize (b i) ≤ 22)
    (G : ℕ) (E : ℚ) : (half b G E).length ≤ 22*m+4 := by
  have hu (l : List (Fin m)) :
      (l.flatMap fun i => letterEdges i (b i)).length ≤ 22*l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have := hb i
      unfold blockSize at this
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      simp only [letterEdges,List.length_append,List.length_map,List.length_cons,List.length_nil]
      unfold letterEdges at ih
      omega
  have hh := hu (List.finRange m)
  rw [List.length_finRange] at hh
  rw [half,List.length_append]
  exact Nat.add_le_add_right hh _

def rebuilt {α : Type} (l : List α) (i : Fin (l++l).length) : α := (l++l).get (prev i)

theorem rebuilt_rotate {α : Type} (l : List α) :
    (List.ofFn (rebuilt l)).rotateLeft 1 = l++l := by
  rw [turn_map]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_map]
  have he := nth_turn (⟨i,h₂⟩ : Fin (l++l).length)
  simp only [rebuilt,show (turn (l++l).length)[i]'(by simpa using h₂) = _ from he,prev_go]
  rfl

theorem repeat_get {α : Type} (l : List α) (i : Fin (l++l).length) :
    (l++l).get (opp i) = (l++l).get i := by
  have hn : 2 ∣ (l++l).length := by simp; omega
  have hh : (l++l).length/2 = l.length := by simp; omega
  simp only [List.get_eq_getElem]
  have he := opp_val hn i
  rw [hh] at he
  split at he
  next ha =>
    rw [List.getElem_append_right (by omega),List.getElem_append_left ha]
    congr; omega
  next ha =>
    have := i.isLt.trans_eq (List.length_append (as := l) (bs := l))
    rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega)]
    congr

theorem rebuilt_opp {α : Type} (l : List α) (i : Fin (l++l).length) :
    rebuilt l (opp i) = rebuilt l i := by
  unfold rebuilt
  rw [next_prev (opp_next (prev_next i)),repeat_get]

def tagList (e : Fin n → EdgeSpec m) : List (Fin n × Bool) :=
  (List.finRange n).map (fun i => (i,false)) ++
  ((List.finRange n).filter fun i => (e i).secondOp.isSome).map (fun i => (i,true))

theorem tag_length (e : Fin n → EdgeSpec m) :
    n ≤ (tagList e).length ∧ (tagList e).length ≤ 2*n := by
  have hh := List.length_filter_le (fun i => (e i).secondOp.isSome) (List.finRange n)
  rw [List.length_finRange] at hh
  simp only [tagList,List.length_append,List.length_map,List.length_finRange]
  omega

theorem tag_nodup (e : Fin n → EdgeSpec m) : (tagList e).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(List.nodup_finRange n).map (by intro i j h; exact congrArg Prod.fst h),
    ((List.nodup_finRange n).filter _).map (by intro i j h; exact congrArg Prod.fst h),?_⟩
  simp

theorem tag_mem (e : Fin n → EdgeSpec m) (i : Fin n) (b : Bool) :
    (i,b) ∈ tagList e ↔ b=false ∨ (e i).secondOp.isSome = true := by
  cases b <;> simp [tagList]

def primary (e : Fin n → EdgeSpec m) (i : Fin n) : Fin (tagList e).length :=
  ⟨i.val,i.isLt.trans_le (tag_length e).1⟩

theorem primary_get (e : Fin n → EdgeSpec m) (i : Fin n) :
    (tagList e).get (primary e i) = (i,false) := by
  simp only [List.get_eq_getElem,primary,tagList]
  rw [List.getElem_append_left (by simp)]
  simp

def columnFor (E : ℚ) (e : EdgeSpec m) : QVec 2 :=
  if e.amplifier then ((E-E⁻¹)/2)⁻¹ • ![e.firstOp 0 1,e.firstOp 0 2]
  else if e.secondOp.isSome then ![1,0]
  else ![e.firstOp 0 1,e.firstOp 0 2]

def setup {m : ℕ} (b : Fin m → LetterBlock) (G : ℕ) (E : ℚ) :
    let l := half b G E
    let e := rebuilt l
    Preset m (l++l).length (tagList e).length :=
  let l := half b G E
  let e := rebuilt l
  have hn : 0 < (l++l).length := (show 0 < l.length from lt_of_lt_of_le (by decide : 0 < 4)
    (half_size b G E)).trans_le (show l.length ≤ (l++l).length by simp)
  ⟨b,G,E,e,point,normal,fun i => columnFor E (e i),
    fun s => ((tagList e).get s).1,fun s => ((tagList e).get s).2,
    primary e ⟨0,hn⟩,⟨(l++l).length-1,Nat.sub_lt hn (by decide)⟩⟩

theorem setup_slots (b : Fin m → LetterBlock) (G : ℕ) (E : ℚ) :
    FixedSlots (setup b G E) := by
  let l := half b G E
  let e := rebuilt l
  have hl : 4 ≤ l.length := half_size _ _ _
  have hn : (l++l).length = l.length+l.length := List.length_append
  have h₁ : 2 < (l++l).length := by omega
  have h₂ : 2 ∣ (l++l).length := by omega
  refine ⟨h₁,h₂,?_,Nat.sub_add_cancel (show 1 ≤ (l++l).length by omega),rebuilt_rotate l,?_,?_⟩
  · simp only [setup,primary_get]
  · intro s
    exact (tag_mem e _ _).mp (List.get_mem _ s)
  · intro i b hb
    obtain ⟨s,hs⟩ := List.mem_iff_get.mp ((tag_mem e i b).mpr hb)
    exact ⟨s,⟨congrArg Prod.fst hs,congrArg Prod.snd hs⟩,fun y hy =>
      (tag_nodup e).get_inj_iff.mp ((Prod.ext hy.1 hy.2).trans hs.symm)⟩

theorem setup_shape (b : Fin m → LetterBlock) (G : ℕ) (E : ℚ) :
    FixedPolygon (setup b G E) := by
  have hn := (setup_slots b G E).1
  have he := (setup_slots b G E).2.1
  refine ⟨point_injective hn he,⟨0,?_⟩,fun _ _ _ => noncollinear hn he,?_⟩
  · intro i j hj
    have hh : j = opp i := Fin.ext hj
    subst j
    change point i+point (opp i) = 0 ∧ normal (opp i) = -normal i ∧
      columnFor E (rebuilt _ (opp i)) = columnFor E (rebuilt _ i)
    rw [point_opp he,normal_opp he,rebuilt_opp,add_neg_cancel]
    exact ⟨rfl,rfl,rfl⟩
  · exact fun _ _ => point_support he

end PolyCircuit
end OpenLoop
end
