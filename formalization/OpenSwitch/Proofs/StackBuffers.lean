module

public import OpenSwitch.Proofs.StackTools

/-!
Save and restore inputs across computations and split a delimited pair into working stacks.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Port

def marker (i : Bool) (u : Bits) := false::i::u

theorem Direct.mark (k : Port) (i : Bool) : Direct (change k (marker i)) :=
  Direct.pushList k [false,i]

def save := Cmd.loop a Option.isSome (atom
  (sendable a (fun i => (Direct.mark x i).seq (Direct.give b i))))

theorem save_spec (u v w z r : Bits) :
    Run save (boxes u v (join r w) z) (boxes [] (u.reverse++v) (join (u.reverse++r) w) z)
      (2*u.length+1) := by
  induction u generalizing v r with
  | nil => exact Run.done _ rfl
  | cons i u ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine (Run.more (k := a) (b := Option.isSome) (s := boxes (i::u) v (join r w) z) rfl
      (Run.act (sendable a (fun j => (Direct.mark x j).seq (Direct.give b j))) ?_)
      (ih (i::v) (i::r))).mono (by simp; omega)
    simp only [send,Function.comp_apply,change_a,change_b,change_x]; rfl

def backup := (atom (Direct.give x true)).seq (save.seq revBA)

theorem backup_spec (u w z : Bits) :
    Run backup (boxes u [] w z) (boxes u [] (join u.reverse w) z) (4*u.length+3) := by
  have h := save_spec u [] w z []
  simp only [List.append_nil] at h
  have hv := revBA_spec [] u.reverse (join u.reverse w) z
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at hv
  exact ((Run.act (Direct.give x true) (by rw [change_x]; rfl)).seq (h.seq hv)).mono (by omega)

def storeY := Cmd.loop a Option.isSome (atom (sendable a (Direct.mark y)))
def putY := (atom (Direct.give y true)).seq storeY

theorem storeY_spec (u w z r : Bits) :
    Run storeY (boxes u [] w (join r z)) (boxes [] [] w (join (u.reverse++r) z)) (2*u.length+1) := by
  induction u generalizing r with
  | nil => exact Run.done _ rfl
  | cons i u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine (Run.more (k := a) (b := Option.isSome) (s := boxes (i::u) [] w (join r z)) rfl
      (Run.act (sendable a (Direct.mark y)) ?_) (ih (i::r))).mono (by simp; omega)
    simp only [send,change_a,change_y]; rfl

theorem putY_spec (u w z : Bits) :
    Run putY (boxes u [] w z) (boxes [] [] w (join u.reverse z)) (2*u.length+2) := by
  have h := storeY_spec u w z []
  rw [List.append_nil] at h
  exact ((Run.act (Direct.give y true) (by rw [change_y]; rfl)).seq h).mono (by omega)

def decodeOne (k t : Port) := atom ((Direct.take k).seq (sendable k (Direct.give t)))
def decode (k t : Port) := (Cmd.loop k more (decodeOne k t)).seq (atom (Direct.take k))

theorem decode_spec (k t : Port) (s : Bits → Bits → Mem)
    (hs : ∀ u v, s u v k = u)
    (ht : ∀ u v, ∀ f : Bits → Bits, change t f (s u v) = s u (f v))
    (hk : ∀ u v, change k List.tail (s u v) = s u.tail v)
    (u v r : Bits) :
    Run (decode k t) (s (join u r) v) (s r (u.reverse++v)) (2*u.length+2) := by
  have hl : Run (.loop k more (decodeOne k t)) (s (join u r) v)
      (s (true::r) (u.reverse++v)) (2*u.length+1) := by
    induction u generalizing v with
    | nil => exact Run.done _ (by rw [sense,hs]; rfl)
    | cons i u ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      refine (Run.more (k := k) (b := more) (s := s (join (i::u) r) v) (by rw [sense,hs]; rfl)
        (Run.act ((Direct.take k).seq (sendable k (Direct.give t))) ?_)
        (ih (i::v))).mono (by simp; omega)
      simp only [Function.comp_apply,send,top,sense,hk,hs,ht]; rfl
  exact hl.seq (Run.act (Direct.take k) (hk _ _))

theorem restoreX (u w z : Bits) : Run (decode x a) (boxes [] [] (join u.reverse w) z)
    (boxes u [] w z) (2*u.length+2) := by
  simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using
    decode_spec x a (fun j k => boxes k [] j z) (fun _ _ => rfl)
      (fun _ _ _ => change_a ..) (fun _ _ => change_x ..) u.reverse [] w

theorem restoreY (u v w z : Bits) : Run (decode y a) (boxes [] v w (join u.reverse z))
    (boxes u v w z) (2*u.length+2) := by
  simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using
    decode_spec y a (fun j k => boxes k v w j) (fun _ _ => rfl)
      (fun _ _ _ => change_a ..) (fun _ _ => change_y ..) u.reverse [] z

theorem split_spec (u v w z : Bits) : Run (decode a b) (boxes (join u v) [] w z)
    (boxes v u.reverse w z) (2*u.length+2) := by
  simpa only [List.append_nil] using
    decode_spec a b (fun j k => boxes j k w z) (fun _ _ => rfl)
      (fun _ _ _ => change_b ..) (fun _ _ => change_a ..) u [] v

end OpenLoop.Timed
end
