module

public import OpenSwitch.Proofs.NumberProgram
/-! Enumeration of integer paths and the connection back to finite diagrams. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace GraphCode
open Relation
variable {A B X Y Q I : Type}

variable {k : ℕ}

def fromProgram (M : Program k A) : Code A := .net M.initial M.terminal
  (fun i => (M.arcs.get i).1) (fun i => (M.arcs.get i).2.2) (fun i => .atom (M.arcs.get i).2.1)

theorem from_run (M : Program k A) (step : A → Rel X) (x y : X) :
    Code.Run step (fromProgram M) x y ↔ Reaches M step x M.terminal y := by
  have he : Edge (fun i => (M.arcs.get i).1) (fun i => (M.arcs.get i).2.2)
      (fun i => step (M.arcs.get i).2.1) = (fun s t : Fin k × X =>
      ∃ a, (s.1,a,t.1) ∈ M.arcs ∧ step a s.2 t.2) := by
    funext s t
    apply propext
    constructor
    · rintro ⟨i,hi,hj,hr⟩
      exact ⟨_,by rw [hi,hj]; exact M.arcs.get_mem i,hr⟩
    · rintro ⟨a,ha,hr⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
      exact ⟨i,by simp only [hi],by simp only [hi],by simpa only [hi] using hr⟩
  unfold Reaches
  rw [← he]
  rfl

open Primrec

section
variable [Primcodable X]

def traceStep (R : Rel X) (s : X × Bool) (x : X) :=
  (x,s.2 && decide (R s.1 x))

omit [Primcodable X] in
theorem trace_iff (R : Rel X) (x y : X) :
    ReflTransGen R x y ↔ ∃ l : List X, l.foldl (traceStep R) (x,true) = (y,true) := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨[],rfl⟩
    | @tail u v _ h ih =>
      obtain ⟨l,hl⟩ := ih
      exact ⟨l++[v],by rw [List.foldl_concat,hl]; simp [traceStep,h]⟩
  · rintro ⟨l,h⟩
    induction l using List.reverseRecOn generalizing y with
    | nil => simp at h; exact h ▸ ReflTransGen.refl
    | append_singleton l a ih =>
      rw [List.foldl_concat] at h
      generalize he : List.foldl _ _ l = z at h
      obtain ⟨u,b⟩ := z
      simp [traceStep] at h
      obtain ⟨rfl,rfl,ha⟩ := h
      exact (ih u he).tail ha

theorem trace_pr {R : Rel X} (h : PrimrecRel R) (x : X) :
    Primrec fun l : List X => l.foldl (traceStep R) (x,true) := by
  have ht : Primrec₂ (fun (_ : List X) (p : (X × Bool) × X) => traceStep R p.1 p.2) := by
    apply Primrec₂.mk
    exact (snd.comp snd).pair (Primrec.and.comp (snd.comp (fst.comp snd))
      (h.comp (fst.comp (fst.comp snd)) (snd.comp snd)).decide)
  exact list_foldl Primrec.id (const _) ht

end

theorem number_move_pr (a : NumberOp) : PrimrecRel (numberMove a) := by
  cases a with
  | inc => exact (Primrec.eq.comp snd (succ.comp fst)).primrecRel
  | residue d r =>
    exact ((nat_lt.comp (const 0) (const d)).and
      ((Primrec.eq.comp (nat_mod.comp fst (const d)) (const r)).and
      (Primrec.eq.comp snd fst))).primrecRel
  | twoThirds =>
    exact ((nat_lt.comp (const 12) fst).and
      (((Primrec.eq.comp (nat_mod.comp fst (const 3)) (const 0)).of_eq
        fun _ => Nat.dvd_iff_mod_eq_zero.symm).and
        (Primrec.eq.comp (nat_mul.comp (const 3) snd) (nat_mul.comp (const 2) fst)))).primrecRel
  | threeQuarters =>
    exact ((nat_lt.comp (const 12) fst).and
      (((Primrec.eq.comp (nat_mod.comp fst (const 4)) (const 0)).of_eq
        fun _ => Nat.dvd_iff_mod_eq_zero.symm).and
        (Primrec.eq.comp (nat_mul.comp (const 4) snd) (nat_mul.comp (const 3) fst)))).primrecRel

def allowedArc (l : List (Fin k × NumberOp × Fin k)) (s t : Fin k × ℕ) :=
  ∃ a, (s.1,a,t.1) ∈ l ∧ numberMove a s.2 t.2

theorem arc_pr (l : List (Fin k × NumberOp × Fin k)) : PrimrecRel (allowedArc l) := by
  induction l with
  | nil =>
    change PrimrecPred (fun p : (Fin k × ℕ) × (Fin k × ℕ) => allowedArc [] p.1 p.2)
    exact (Primrec.eq.comp (const 0) (const (1:ℕ))).of_eq (fun _ => by simp [allowedArc])
  | cons e l ih =>
    obtain ⟨i,a,j⟩ := e
    change PrimrecPred (fun p : (Fin k × ℕ) × (Fin k × ℕ) => allowedArc ((i,a,j)::l) p.1 p.2)
    refine (((Primrec.eq.comp (fst.comp fst) (const i)).and
      ((Primrec.eq.comp (fst.comp snd) (const j)).and
        ((number_move_pr a).comp (snd.comp fst) (snd.comp snd)))).or (ih.comp fst snd)).of_eq ?_
    intro p
    simp only [allowedArc,List.mem_cons,Prod.mk.injEq]
    grind

theorem integer_re (M : Program k NumberOp) :
    REPred fun n => 2 ≤ n ∧ Reaches M numberMove 1 M.terminal n := by
  let test (n : ℕ) (l : List (Fin k × ℕ)) := 2 ≤ n ∧
    l.foldl (traceStep (allowedArc M.arcs)) ((M.initial,1),true) = ((M.terminal,n),true)
  have ht : PrimrecPred (fun p : ℕ × List (Fin k × ℕ) => test p.1 p.2) :=
    (nat_le.comp (const 2) fst).and
      (Primrec.eq.comp ((trace_pr (arc_pr M.arcs) (M.initial,1)).comp snd)
        (((const M.terminal).pair fst).pair (const true)))
  apply (re_exists (P := test) ht.computablePred).of_eq
  intro n
  simp only [test,exists_and_left,Reaches]
  exact and_congr_right fun _ => (trace_iff (allowedArc M.arcs) _ _).symm

end GraphCode
end OpenLoop
end
