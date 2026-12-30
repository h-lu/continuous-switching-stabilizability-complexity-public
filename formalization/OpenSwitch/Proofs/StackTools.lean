module

public import OpenSwitch.Proofs.StackCode

/-!
Verify the elementary push, transfer, clearing and reversal routines on bit stacks.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Port

@[simp] theorem change_a (g : Bits → Bits) (u v w z : Bits) :
    change a g (boxes u v w z) = boxes (g u) v w z := by funext k; cases k <;> rfl
@[simp] theorem change_b (g : Bits → Bits) (u v w z : Bits) :
    change b g (boxes u v w z) = boxes u (g v) w z := by funext k; cases k <;> rfl
@[simp] theorem change_x (g : Bits → Bits) (u v w z : Bits) :
    change x g (boxes u v w z) = boxes u v (g w) z := by funext k; cases k <;> rfl
@[simp] theorem change_y (g : Bits → Bits) (u v w z : Bits) :
    change y g (boxes u v w z) = boxes u v w (g z) := by funext k; cases k <;> rfl

def bit (o : Option Bool) := o.getD false
def top (k : Port) (s : Mem) := sense k bit s
def present (k : Port) (s : Mem) := sense k Option.isSome s
def more (o : Option Bool) := !bit o

def pack : Bits → Bits
  | [] => [true]
  | i::l => false::i::pack l

def join (u v : Bits) := pack u ++ v

@[simp] theorem pack_length (u : Bits) : (pack u).length = 2*u.length+1 := by
  induction u <;> simp [pack, *]; omega

@[simp] theorem join_length (u v : Bits) : (join u v).length = 2*u.length+1+v.length := by
  simp [join]

abbrev atom {f : Mem → Mem} (h : Direct f) := Cmd.act f h

theorem Run.act {f : Mem → Mem} {s t} (h : Direct f) (he : f s = t) : Run (atom h) s t 1 :=
  he ▸ Run.step h s

def send (k : Port) (f : Bool → Mem → Mem) (s : Mem) := f (top k s) (change k List.tail s)

theorem sendable (k : Port) {f : Bool → Mem → Mem} (h : ∀ b, Direct (f b)) :
    Direct (send k f) := by
  have ht := Direct.split k bit ((Direct.take k).seq (h true)) ((Direct.take k).seq (h false))
  have he : send k f = (fun s => cond (sense k bit s)
      (f true (change k List.tail s)) (f false (change k List.tail s))) := by
    funext s; simp only [send,top]; cases sense k bit s <;> rfl
  rw [he]; exact ht

theorem Direct.pushList (k : Port) (l : Bits) : Direct (change k (l ++ ·)) := by
  induction l with
  | nil =>
    have he : change k ([] ++ ·) = id := by
      funext s; simp [change]
    rw [he]; exact Direct.skip
  | cons b l ih =>
    have he : change k ((b::l) ++ ·) = change k (b::·) ∘ change k (l ++ ·) := by
      funext s; simp [change]
    rw [he]; exact ih.seq (Direct.give _ _)

def erase := Cmd.loop a Option.isSome (atom (Direct.take a))

theorem erase_spec (u v w z : Bits) : Run erase (boxes u v w z) (boxes [] v w z) (2*u.length+1) := by
  induction u with
  | nil => exact Run.done _ rfl
  | cons i u ih =>
    exact (Run.more (k := a) (b := Option.isSome) (s := boxes (i::u) v w z) rfl
      (Run.act (Direct.take a) (by rw [change_a]; rfl)) ih).mono (by simp; omega)

def revAB := Cmd.loop a Option.isSome (atom (sendable a (fun i => Direct.give b i)))
def revBA := Cmd.loop b Option.isSome (atom (sendable b (fun i => Direct.give a i)))

theorem revAB_spec (u v w z : Bits) :
    Run revAB (boxes u v w z) (boxes [] (u.reverse++v) w z) (2*u.length+1) := by
  induction u generalizing v with
  | nil => exact Run.done _ rfl
  | cons i u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine (Run.more (k := a) (b := Option.isSome) (s := boxes (i::u) v w z) rfl
      (Run.act (sendable a (fun j => Direct.give b j)) ?_) (ih (i::v))).mono (by simp; omega)
    simp only [send,change_a,change_b]; rfl

theorem revBA_spec (u v w z : Bits) :
    Run revBA (boxes u v w z) (boxes (v.reverse++u) [] w z) (2*v.length+1) := by
  induction v generalizing u with
  | nil => exact Run.done _ rfl
  | cons i v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine (Run.more (k := b) (b := Option.isSome) (s := boxes u (i::v) w z) rfl
      (Run.act (sendable b (fun j => Direct.give a j)) ?_) (ih (i::u))).mono (by simp; omega)
    simp only [send,change_b,change_a]; rfl

end OpenLoop.Timed
end
