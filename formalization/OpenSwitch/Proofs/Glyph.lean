module

public import OpenSwitch.Proofs.FastRules
public import OpenSwitch.Proofs.FastLength

/-!
Represent values by bit strings and track polynomial bounds under pairing, lists and
conditional evaluation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


/-- Internal data formats for the four-stack compiler. -/
class Glyph (α : Type) where
  write : α → Bits

export Glyph (write)
def weight {α : Type} [Glyph α] (x : α) := (write x).length

instance : Glyph Bool := ⟨fun i => [i]⟩
instance : Glyph ℕ := ⟨unary⟩

structure Blob where
  data : Bits

instance : Glyph Blob := ⟨Blob.data⟩
instance {α β : Type} [Glyph α] [Glyph β] : Glyph (α × β) :=
  ⟨fun x => join (write x.1) (write x.2)⟩

def writeList {α : Type} [Glyph α] : List α → Bits
  | [] => []
  | a::l => join (write a) (writeList l)

instance {α : Type} [Glyph α] : Glyph (List α) := ⟨writeList⟩

variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

@[simp] theorem wt_bool (a : Bool) : weight a = 1 := rfl
@[simp] theorem wt_nat (a : ℕ) : weight a = a := unary_len _
@[simp] theorem wt_blob (a : Bits) : weight (Blob.mk a) = a.length := rfl
@[simp] theorem wt_pair (a : α) (b : β) : weight (a,b) = 2*weight a+1+weight b :=
  join_length _ _
@[simp] theorem wt_nil : weight ([] : List α) = 0 := rfl
@[simp] theorem wt_cons (a : α) (l : List α) : weight (a::l) = 2*weight a+1+weight l :=
  join_length _ _
@[simp] theorem wt_append (l r : List α) : weight (l++r) = weight l + weight r := by
  induction l <;> simp [*,Nat.add_assoc]
@[simp] theorem wt_reverse (l : List α) : weight l.reverse = weight l := by
  induction l <;> simp [*]; omega
theorem wt_len (l : List α) : l.length ≤ weight l := by
  induction l <;> simp [*]; omega
theorem wt_mem {a : α} {l : List α} (h : a ∈ l) : weight a ≤ weight l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [wt_cons]
    rcases List.mem_cons.mp h with rfl|ha
    · omega
    · specialize ih ha; omega

theorem wt_bound {l : List α} {m : ℕ} (h : ∀ a ∈ l, weight a ≤ m) :
    weight l ≤ l.length * (2*m+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    specialize ih fun x hx => h x (by simp [hx])
    have ha := h a (by simp)
    rw [wt_cons,List.length_cons,Nat.succ_mul l.length]
    omega

theorem write_append (l r : List α) : write (l++r) = write l ++ write r := by
  change writeList _ = writeList _ ++ writeList _
  induction l <;> simp [writeList, *, join]

def Works (c : ι → Bits) (f : ι → α) := Fast c fun i => write (f i)
def Tests (c : ι → Bits) (P : ι → Prop) := Works c fun i => decide (P i)

namespace Works
theorem fast (h : Works c f) : Fast c (fun i => write (f i)) := h
theorem size (h : Works c f) : Small (fun i => (c i).length) (fun i => weight (f i)) :=
  h.fast.size

theorem bound (h : Works c u) : Small (fun i => (c i).length) u := by
  simpa only [wt_nat] using h.size

theorem self (α : Type) [Glyph α] : Works (write : α → Bits) id := Fast.self _

theorem const (a : α) : Works c fun _ => a := Fast.const _
theorem eq (h : Works c f) (e : ∀ i, f i = g i) : Works c g := funext e ▸ h
theorem sub (h : Works c f) (r : κ → ι) : Works (fun k => c (r k)) (fun k => f (r k)) :=
  h.fast.sub r
theorem along (h : Works c f) (r : κ → ι) {d : κ → Bits} (hc : Fast d (fun k => c (r k))) :
    Works d (fun k => f (r k)) := h.fast.along r hc
theorem comp {h : α → β} (hh : Works write h) (hf : Works c f) :
    Works c (fun i => h (f i)) := hh.along f hf.fast

theorem pair {l : ι → β} (h : Works c f) (k : Works c l) :
    Works c (fun i => (f i,l i)) := h.fast.pair k.fast

theorem fst {l : ι → α × β} (h : Works c l) : Works c fun i => (l i).1 :=
  Fast.left (f := fun i => write (l i).1) (g := fun i => write (l i).2) h.fast

theorem snd {l : ι → α × β} (h : Works c l) : Works c fun i => (l i).2 :=
  Fast.right (f := fun i => write (l i).1) (g := fun i => write (l i).2) h.fast

theorem branch (ht : Works c b)
    (h : Works (fun k : {i // b i = true} => c k) (fun k => f k))
    (l : Works (fun k : {i // b i = false} => c k) (fun k => f k)) : Works c f :=
  Fast.branch (b := b) ht.fast h.fast l.fast

theorem cond (ht : Works c b) (h : Works c f) (l : Works c g) :
    Works c fun i => if b i then f i else g i :=
  (Fast.cond (b := b) ht.fast h.fast l.fast).eq fun i => by dsimp only; split <;> rfl

theorem wt (h : Works c f) : Works c fun i => weight (f i) := h.fast.length
theorem cons {l : ι → List α} (h : Works c f) (k : Works c l) :
    Works c (fun i => f i :: l i) := h.fast.pair k.fast
theorem singleton (h : Works c f) : Works c (fun i => [f i]) := h.cons (const [])
theorem append {l r : ι → List α} (h : Works c l) (k : Works c r) :
    Works c (fun i => l i ++ r i) := (h.fast.append k.fast).eq fun _ => (write_append _ _).symm

theorem add (h : Works c u) (k : Works c v) : Works c (fun i => u i + v i) :=
  (h.fast.append k.fast).eq fun i => by
    change unary _ ++ unary _ = unary _
    simp only [unary,List.replicate_add]
theorem succ (h : Works c u) : Works c (fun i => u i + 1) := h.add (const 1)
theorem pred (h : Works c u) : Works c (fun i => u i - 1) :=
  h.fast.tail.eq fun i => by
    change (unary (u i)).tail = unary (u i - 1)
    cases u i <;> rfl
end Works

theorem Fast.blob {r : ι → Bits} (h : Fast c r) : Works c (fun i => Blob.mk (r i)) := h
theorem Fast.start (c : ι → Bits) : Works c (fun i => Blob.mk (c i)) := Fast.self _

end OpenLoop.Timed
end
