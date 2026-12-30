module

public import OpenSwitch.Proofs.Optional
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.FinRange

/-!
Successors, predecessors, antipodes and the traversal order of polygon vertices.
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

variable {i j k : Fin n}

def go (j : Fin n) (r : ℕ) : Fin n := ⟨(j.val+r)%n,Nat.mod_lt _ (by have := j.isLt; omega)⟩
def prev (i : Fin n) : Fin n :=
  ⟨if i.val=0 then n-1 else i.val-1,by have := i.isLt; split <;> omega⟩
abbrev opp (i : Fin n) := go i (n/2)

@[simp] theorem go_zero (i : Fin n) : go i 0 = i :=
  Fin.ext (by simp [go,Nat.mod_eq_of_lt i.isLt])
@[simp] theorem go_n (i : Fin n) : go i n = i :=
  Fin.ext (by simp [go,Nat.mod_eq_of_lt i.isLt])

theorem go_add (i : Fin n) (r s : ℕ) : go (go i r) s = go i (r+s) := by
  ext; simp only [go,Nat.mod_add_mod,Nat.add_assoc]

theorem next_iff : NextVertex j i ↔ i = go j 1 :=
  ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem next_cases (h : NextVertex j i) :
    i.val=j.val+1 ∨ (i.val=0 ∧ j.val+1=n) := by
  by_cases hj : j.val+1=n
  · exact Or.inr ⟨by rw [show i.val = _ from h,hj,Nat.mod_self],hj⟩
  exact Or.inl (h.trans (Nat.mod_eq_of_lt (by omega)))

theorem next_ne (hn : 1 < n) (h : NextVertex j i) : j ≠ i := by
  intro he; subst j; have := next_cases h; omega

theorem prev_next (i : Fin n) : NextVertex (prev i) i := by
  unfold NextVertex prev
  simp only
  split
  next hi => rw [Nat.sub_add_cancel (by omega),Nat.mod_self,hi]
  next hi => rw [Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt i.isLt]

theorem next_prev (h : NextVertex j i) : prev i = j := by
  have := next_cases h
  apply Fin.ext
  unfold prev; simp only; split <;> omega

theorem prev_go (i : Fin n) : prev (go i 1) = i := next_prev (next_iff.mpr rfl)

theorem opp_next (h : NextVertex j i) : NextVertex (opp j) (opp i) := by
  rw [next_iff] at h ⊢
  rw [h,opp,opp,go_add,go_add,add_comm]

theorem opp_opp (hn : 2 ∣ n) (i : Fin n) : opp (opp i) = i := by
  rw [opp,opp,go_add,show n/2+n/2=n by omega,go_n]

def opposite (hn : 2 ∣ n) : Equiv.Perm (Fin n) :=
  ⟨opp,opp,opp_opp hn,opp_opp hn⟩

theorem opp_val (hn : 2 ∣ n) (i : Fin n) :
    (opp i).val = if i.val < n/2 then i.val+n/2 else i.val-n/2 := by
  change (i.val+n/2)%n = _
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem rotateLeft_one {α : Type} (l : List α) : l.rotateLeft 1 = l.rotate 1 := by
  unfold List.rotateLeft
  by_cases hl : l.length ≤ 1
  · cases l with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp
      | cons => simp at hl
  · simp only [hl,↓reduceIte,List.rotate_eq_drop_append_take_mod]

def turn (n : ℕ) := (List.finRange n).rotateLeft 1

@[simp] theorem length_turn (n : ℕ) : (turn n).length = n := by simp [turn,rotateLeft_one]

theorem turn_map {α : Type} (f : Fin n → α) :
    (List.ofFn f).rotateLeft 1 = (turn n).map f := by
  rw [List.ofFn_eq_map,turn,rotateLeft_one,rotateLeft_one,List.map_rotate]

theorem turn_perm (n : ℕ) : (turn n).Perm (List.finRange n) := by
  rw [turn,rotateLeft_one]
  exact List.rotate_perm _ _

theorem nth_turn (i : Fin n) :
    (turn n)[i.val]'(by simp) = go i 1 := by
  apply Fin.ext
  simp [turn,rotateLeft_one,List.getElem_rotate,go]

theorem turn_next (h : NextVertex j i) :
    (turn n)[j.val]'(by simp) = i := (nth_turn j).trans (next_iff.mp h).symm

theorem map_turn_get {α : Type} (f : Fin n → α) (h : NextVertex j i) :
    ((turn n).map f)[j.val]'(by simp) = f i := by
  rw [List.getElem_map,turn_next h]

theorem turn_all (i : Fin n) : i ∈ turn n :=
  (turn_perm n).mem_iff.mpr (List.mem_finRange i)

theorem turn_nodup (n : ℕ) : (turn n).Nodup :=
  (turn_perm n).nodup_iff.mpr (List.nodup_finRange n)

end PolyCircuit
end OpenLoop
end
