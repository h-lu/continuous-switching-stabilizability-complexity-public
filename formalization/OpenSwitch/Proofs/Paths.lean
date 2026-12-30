module

public import OpenSwitch.Proofs.BoundedJumps

/-!
Classify forward paths and read off the planar letters selected during a traversal.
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

@[simp] theorem disc_nil (A : Table m d) : discrete A [] = 1 := rfl

@[simp] theorem disc_cons (A : Table m d) (a : Fin m) (w : List (Fin m)) :
    discrete A (a::w) = discrete A w * A a := by
  simp [discrete]

theorem disc_append (A : Table m d) (w z : List (Fin m)) :
    discrete A (w++z) = discrete A z * discrete A w := by
  simp [discrete]

abbrev base (P : Preset m n h) := P.vertex P.root

def stop (P : Preset m n h) (j : Fin n) : List (Fin h) → Fin n
  | [] => j
  | s::w => stop P (P.vertex s) w

def value (P : Preset m n h) (ε : ℚ) (j : Fin n) : List (Fin h) → RatMat 3
  | [] => 1
  | s::w => value P ε (P.vertex s) w * crossRead P s j ε

def route (P : Preset m n h) (j : Fin n) : List (Fin h) → List (Fin h)
  | [] => []
  | s::w => if j=P.vertex s then route P (P.vertex s) w else s :: route P (P.vertex s) w

def signpost (e : EdgeSpec m) (b : Bool) :=
  if b then e.secondOp.map Prod.fst else none

def tag (P : Preset m n h) (s : Fin h) := signpost (P.edge (P.vertex s)) (P.alt s)

def labels (P : Preset m n h) (w : List (Fin h)) := w.filterMap (tag P)

def Walk (P : Preset m n h) (j : Fin n) (w : List (Fin h)) :=
  (j::w.map P.vertex).IsChain (fun a b => a=b ∨ NextVertex a b)

def March (P : Preset m n h) (j : Fin n) (w : List (Fin h)) :=
  (j::w.map P.vertex).IsChain NextVertex

variable {w z : List (Fin h)} {ε : ℚ}

@[simp] theorem walk_nil (P : Preset m n h) (j : Fin n) : Walk P j [] := by simp [Walk]
@[simp] theorem march_nil (P : Preset m n h) (j : Fin n) : March P j [] := by simp [March]

@[simp] theorem walk_step :
    Walk P j (s::w) ↔ (j=P.vertex s ∨ NextVertex j (P.vertex s)) ∧ Walk P (P.vertex s) w := by
  simp [Walk,List.isChain_cons_cons]

@[simp] theorem march_step :
    March P j (s::w) ↔ NextVertex j (P.vertex s) ∧ March P (P.vertex s) w := by
  simp [March,List.isChain_cons_cons]

theorem stop_append (P : Preset m n h) (j : Fin n) (w z : List (Fin h)) :
    stop P j (w++z) = stop P (stop P j w) z := by
  induction w generalizing j <;> simp_all [stop]

theorem value_append (P : Preset m n h) (ε : ℚ) (j : Fin n) (w z : List (Fin h)) :
    value P ε j (w++z) = value P ε (stop P j w) z * value P ε j w := by
  induction w generalizing j with
  | nil => simp [value,stop]
  | cons s w ih => simp [value,stop,ih,mul_assoc]

theorem march_append : March P j (w++z) ↔ March P j w ∧ March P (stop P j w) z := by
  induction w generalizing j with
  | nil => simp [stop]
  | cons => simp_all [stop,and_assoc]

theorem walk_append : Walk P j (w++z) ↔ Walk P j w ∧ Walk P (stop P j w) z := by
  induction w generalizing j with
  | nil => simp [stop]
  | cons => simp_all [stop,and_assoc]

theorem route_append (P : Preset m n h) (j : Fin n) (w z : List (Fin h)) :
    route P j (w++z) = route P j w ++ route P (stop P j w) z := by
  induction w generalizing j with
  | nil => simp [route,stop]
  | cons s w ih => by_cases hj : j=P.vertex s <;> simp [hj,stop,route,ih]

theorem route_end (P : Preset m n h) (j : Fin n) (w : List (Fin h)) :
    stop P j (route P j w) = stop P j w := by
  induction w generalizing j with
  | nil => rfl
  | cons s w ih => by_cases hj : j=P.vertex s <;> simp [hj,stop,route,ih]

theorem March.walk (hw : March P j w) : Walk P j w :=
  by
    induction w generalizing j with
    | nil => exact walk_nil _ _
    | cons s w ih =>
      obtain ⟨he,ht⟩ := march_step.mp hw
      exact walk_step.mpr ⟨Or.inr he,ih ht⟩

theorem March.route_eq (hn : 2 < n) (hw : March P j w) : route P j w = w := by
  induction w generalizing j with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨ha,hb⟩ := march_step.mp hw
    rw [route,ite_eq_right (next_ne (by omega) ha),ih hb]

theorem Walk.march (hw : Walk P j w) : March P j (route P j w) := by
  induction w generalizing j with
  | nil => exact march_nil _ _
  | cons s w ih =>
    obtain ⟨he,ht⟩ := walk_step.mp hw
    rw [route]
    split
    next h => rw [h]; exact ih ht
    next h => exact march_step.mpr ⟨he.resolve_left h,ih ht⟩

theorem value_route (ha : FixedData A P) (ε : ℚ) (j : Fin n) (w : List (Fin h)) :
    value P ε j w = value P ε j (route P j w) := by
  induction w generalizing j with
  | nil => rfl
  | cons s w ih =>
    rw [route,value]
    split
    next h => rw [h,crossRead,stay ha,mul_one,ih]
    next h => rw [value,ih]

theorem Walk.value_eq (hw : Walk P j w) (ha : FixedData A P) (he : 0 < ε) :
    value P ε j w = discrete (operation P) (route P j w) := by
  induction w generalizing j with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨hh,ht⟩ := walk_step.mp hw
    rw [route,value,ih ht]
    split
    next h => rw [h,crossRead,stay ha,mul_one]
    next h => rw [disc_cons,crossRead,predecessor ha he (hh.resolve_left h)]

theorem close_value (P : Preset m n h) (ε : ℚ) (j : Fin n) (w : List (Fin h)) :
    let C := circuit P ε
    C.V C.root * discrete (projections C) w * C.U j = value P ε j (w++[P.root]) := by
  induction w generalizing j with
  | nil => simp [value,crossRead]; rfl
  | cons s w ih =>
    dsimp only
    rw [List.cons_append,value,← ih,disc_cons]
    simp only [projections,crossRead,Matrix.mul_assoc]
    rfl

theorem forward_iff :
    Forward (circuit P ε) j w ↔ Walk P j (w++[P.root]) := by
  simp [Forward,itinerary,Walk,circuit]

theorem close_end (P : Preset m n h) (j : Fin n) (w : List (Fin h)) :
    stop P j (w++[P.root]) = base P := by rw [stop_append]; rfl

theorem move_count (P : Preset m n h) (ε : ℚ) (j : Fin n) (w : List (Fin h)) :
    moves (circuit P ε) j w = (route P j (w++[P.root])).length := by
  induction w generalizing j with
  | nil =>
    by_cases h : j=P.vertex P.root <;> simp [moves,itinerary,circuit,route,h]
  | cons s w ih =>
    simp only [moves,itinerary,List.map_cons,List.cons_append,List.tail_cons,
      List.zip_cons_cons,List.filter_cons] at ih ⊢
    by_cases h : j=P.vertex s <;> simp only [route,h,↓reduceIte,ne_eq,List.length_cons] <;> simpa [circuit,h] using ih (P.vertex s)

theorem taken_eq (P : Preset m n h) (j : Fin n) (w : List (Fin h)) :
    takenLetters P j w = labels P (route P j (w++[P.root])) := by
  induction w generalizing j with
  | nil =>
    by_cases h : j=P.vertex P.root <;>
      simp [takenLetters,labels,route,h,tag,signpost,List.filterMap_cons]
  | cons s w ih =>
    simp only [takenLetters,List.map_cons,List.cons_append,List.zip_cons_cons,labels] at ih ⊢
    by_cases h : j=P.vertex s <;> simp [List.filterMap_cons,h,route,ih,tag,signpost]

end PolyCircuit
end OpenLoop
end
