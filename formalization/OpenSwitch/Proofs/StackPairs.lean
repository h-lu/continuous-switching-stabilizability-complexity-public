module

public import OpenSwitch.Proofs.StackBuffers

/-!
Combine and project framed results and concatenate words with explicit stack transitions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Port

def markB := Cmd.loop b Option.isSome (atom (sendable b (Direct.mark a)))

theorem markB_spec (u v w z r : Bits) :
    Run markB (boxes (join r u) v w z) (boxes (join (v.reverse++r) u) [] w z) (2*v.length+1) := by
  induction v generalizing r with
  | nil => exact Run.done _ rfl
  | cons i v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine (Run.more (k := b) (b := Option.isSome) (s := boxes (join r u) (i::v) w z) rfl
      (Run.act (sendable b (Direct.mark a)) ?_) (ih (i::r))).mono (by simp; omega)
    simp only [send,change_b,change_a]; rfl

def combine := revAB.seq ((decode y a).seq ((atom (Direct.give a true)).seq markB))

theorem combine_spec (u v w z : Bits) : Run combine (boxes u [] w (join v.reverse z))
    (boxes (join u v) [] w z) (4*u.length+2*v.length+5) := by
  have hr := revAB_spec u [] w (join v.reverse z)
  rw [List.append_nil] at hr
  have ht := markB_spec v u.reverse w z []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at ht
  have hh := Run.act (s := boxes v u.reverse w z) (Direct.give a true) (change_a _ _ _ _ _)
  exact (hr.seq ((restoreY v u.reverse w z).seq (hh.seq ht))).mono (by omega)

def together (p q : Cmd) := backup.seq (q.seq (putY.seq ((decode x a).seq (p.seq combine))))

theorem together_spec {u l r : Bits} {p q : Cmd} {m n : ℕ}
    (hl : ∀ w z, Run p (boxes u [] w z) (boxes l [] w z) m)
    (hr : ∀ w z, Run q (boxes u [] w z) (boxes r [] w z) n) (w z : Bits) :
    Run (together p q) (boxes u [] w z) (boxes (join l r) [] w z)
        (6*u.length+4*l.length+4*r.length+m+n+12) :=
  ((backup_spec u w z).seq ((hr _ _).seq ((putY_spec _ _ _).seq ((restoreX _ _ _).seq
    ((hl _ _).seq (combine_spec _ _ _ _)))))).mono (by omega)

def firstPart := (decode a b).seq (erase.seq revBA)
def secondPart := (decode a b).seq (.loop b Option.isSome (atom (Direct.take b)))
def concat := (decode a b).seq revBA

theorem firstPart_spec (u v w z : Bits) : Run firstPart (boxes (join u v) [] w z)
    (boxes u [] w z) (4*u.length+2*v.length+4) := by
  have ht := revBA_spec [] u.reverse w z
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at ht
  exact ((split_spec u v w z).seq ((erase_spec _ _ _ _).seq ht)).mono (by omega)

theorem secondPart_spec (u v w z : Bits) : Run secondPart (boxes (join u v) [] w z)
    (boxes v [] w z) (4*u.length+3) := by
  have hh (l : Bits) : Run (.loop b Option.isSome (atom (Direct.take b))) (boxes v l w z)
      (boxes v [] w z) (2*l.length+1) := by
    induction l with
    | nil => exact Run.done _ rfl
    | cons i l ih =>
      exact (Run.more (k := b) (b := Option.isSome) (s := boxes v (i::l) w z) rfl
        (Run.act (Direct.take b) (change_b ..)) ih).mono (by simp; omega)
  exact ((split_spec u v w z).seq (hh _)).mono (by rw [List.length_reverse]; omega)

theorem concat_spec (u v w z : Bits) : Run concat (boxes (join u v) [] w z)
    (boxes (u++v) [] w z) (4*u.length+3) := by
  have ht := revBA_spec v u.reverse w z
  rw [List.reverse_reverse,List.length_reverse] at ht
  exact ((split_spec u v w z).seq ht).mono (by omega)

end OpenLoop.Timed
end
