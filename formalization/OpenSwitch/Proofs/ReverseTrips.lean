module

public import OpenSwitch.Proofs.TripleRead

/-!
Compare forward and reversed paths by the actual changes of vertex, allowing stationary steps.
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

def changes : List (Fin n) → ℕ
  | a::b::l => (if a=b then 0 else 1) + changes (b::l)
  | _ => 0

theorem changes_eq (p : List (Fin n)) :
    changes p = ((p.zip p.tail).filter fun a => decide (a.1 ≠ a.2)).length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => simp [changes]
    | cons b p =>
      rw [changes,ih]
      by_cases h : a=b <;> simp [h,add_comm]

theorem changes_snoc (p : List (Fin n)) (a b : Fin n) :
    changes (p++[a,b]) = (if a=b then 0 else 1)+changes (p++[a]) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => simp [changes,add_comm]
    | cons y p =>
      simp only [List.cons_append] at ih ⊢
      rw [changes,changes.eq_1 x y (p++[a]),ih]
      omega

theorem changes_rev (p : List (Fin n)) : changes p.reverse = changes p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      rw [List.reverse_cons] at ih
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append,changes_snoc,ih,
        changes]
      by_cases he : a=b <;> simp [he,Ne.symm]

variable {C : Circuit n h} {w : List (Fin h)} {ε : ℚ}

theorem reverse_root (C : Circuit n h) (w : List (Fin h)) :
    itinerary C (C.vertex C.root) w.reverse = (itinerary C (C.vertex C.root) w).reverse := by
  simp [itinerary]

theorem same_moves (C : Circuit n h) (w : List (Fin h)) :
    moves C (C.vertex C.root) w.reverse = moves C (C.vertex C.root) w := by
  simp only [moves,← changes_eq,reverse_root,changes_rev]

def Backwards (P : Preset m n h) (j : Fin n) (w : List (Fin h)) :=
  (j::w.map P.vertex).IsChain (fun a b => b=a ∨ NextVertex b a)

theorem backwards (hw : Forward (circuit P ε) (base P) w.reverse) :
    Backwards P (base P) (w++[P.root]) := by
  change Forward (circuit P ε) ((circuit P ε).vertex (circuit P ε).root) w.reverse at hw
  rw [Forward,reverse_root,List.isChain_reverse] at hw
  simp only [Backwards,List.map_append,List.map_singleton]
  exact hw

theorem back_and_fwd (hn : 2 < n) (hw : Walk P j w) (hb : Backwards P j w) :
    route P j w = [] := by
  induction w generalizing j with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨ht,hf⟩ := walk_step.mp hw
    rw [Backwards,List.map_cons,List.isChain_cons_cons] at hb
    have hj : j=P.vertex s := ht.resolve_right (fun he =>
      next_irrev hn he (hb.1.resolve_left (next_ne (by omega) he).symm))
    rw [route,ite_eq_left hj,ih hf hb.2]

theorem still_output (ha : FixedData A P) (he : 0 < ε)
    (hw : Forward (circuit P ε) (base P) w)
    (hb : Forward (circuit P ε) (base P) w.reverse) :
    output (circuit P ε) (rootColumn (circuit P ε)) w = storedStart := by
  have hf := forward_iff.mp hw
  have hr := back_and_fwd ha.2.2.2.1.1 hf (backwards hb)
  rw [output,rootColumn,Matrix.mulVec_mulVec,close_value,
    show (circuit P ε).vertex (circuit P ε).root = base P by rfl,
    hf.value_eq ha he,hr,disc_nil,Matrix.one_mulVec]

end PolyCircuit
end OpenLoop
end
