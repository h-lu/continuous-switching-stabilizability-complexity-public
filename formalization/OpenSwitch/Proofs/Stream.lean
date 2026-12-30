module

public import OpenSwitch.Proofs.PrimMatrices

/-!
Decode dependent vector and matrix sizes from a bit stream and verify each reader on canonical
inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Stream
open Primrec Calc
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

abbrev Reader (α : Type) := Bits → α × Bits

def pair (r : Reader α) (s : Reader β) : Reader (α × β) := fun w =>
  let x := r w
  let y := s x.2
  ((x.1,y.1),y.2)

def post (r : Reader α) (f : α → β) : Reader β :=
  fun w => (f (r w).1,(r w).2)

def sized (r : Reader α) : Reader (List α) := fun w =>
  let a := readNat w
  readMany r a.1 a.2

def bit : Reader Bool := fun w => (w.headI,w.tail)

theorem pair_pr {r : Reader α} {s : Reader β} (hr : Primrec r) (hs : Primrec s) :
    Primrec (pair r s) :=
  have h := hs.comp (snd.comp hr)
  ((fst.comp hr).pair (fst.comp h)).pair (snd.comp h)

theorem post_pr {r : Reader α} {f : α → β} (hr : Primrec r) (hf : Primrec f) :
    Primrec (post r f) := (hf.comp (fst.comp hr)).pair (snd.comp hr)

theorem many_pr {r : Reader α} (hr : Primrec r) : Primrec₂ (readMany r) :=
  Primrec₂.mk (readMany_pr (r := fun _ => r) (Primrec₂.mk (hr.comp snd)) fst snd)

theorem sized_pr {r : Reader α} (hr : Primrec r) : Primrec (sized r) :=
  (many_pr hr).comp (fst.comp readNat_pr) (snd.comp readNat_pr)

theorem bit_pr : Primrec bit := list_headI.pair list_tail

@[simp] theorem bit_out (b : Bool) (s : Bits) : bit ([b]++s) = (b,s) := rfl

omit [Primcodable α] in
theorem many_out {r : Reader α} {c : α → Bits} (h : ∀ a s, r (c a ++ s) = (a,s))
    (l : List α) (s : Bits) : readMany r l.length (putList c l ++ s) = (l,s) := by
  have hh := readMany_code (v := id) h l.get s
  have he : List.ofFn (fun i => c (l.get i)) = l.map c :=
    List.map_ofFn.symm.trans (congrArg _ (List.ofFn_get l))
  simpa only [putList,he,List.ofFn_get,id_eq] using hh

omit [Primcodable α] in
theorem sized_out {r : Reader α} {c : α → Bits} (h : ∀ a s, r (c a ++ s) = (a,s))
    (l : List α) (s : Bits) : sized r (natCode l.length ++ (putList c l ++ s)) = (l,s) := by
  simp only [sized,readNat_code,many_out h]

def toVec (n : ℕ) (v : List ℚ) : QVec n := fun i => v.getD i.val 0

def vector (d : ℕ) : Reader (QVec d) := post (readMany readRat d) (toVec d)

theorem vector_pr (d : ℕ) : Primrec (vector d) :=
  post_pr ((many_pr readRat_pr).comp (const _) Primrec.id)
    (fn fun i => (list_getD _).comp Primrec.id (const i.val))

@[simp] theorem vector_read (v : QVec d) (s : Bits) : vector d (vectorCode v ++ s) = (v,s) := by
  rw [vector,post,vectorCode,readMany_code (c := ratCode) (v := id) readRat_code]
  congr 1; ext i; exact getD_ofFn _ _ _

def rect (m d : ℕ) : Reader (Rect m d) :=
  post (readMany (vector d) m) fun v => Matrix.of (fun i => v.getD i.val 0)

theorem rect_pr (m d : ℕ) : Primrec (rect m d) :=
  post_pr ((many_pr (vector_pr d)).comp (const _) Primrec.id)
    (mat fun i j => atFn ((list_getD _).comp Primrec.id (const i.val)) j)

@[simp] theorem rect_read (M : Rect m d) (s : Bits) : rect m d (rectCode M ++ s) = (M,s) := by
  have h := readMany_code (r := vector d) (c := vectorCode) (v := id) vector_read (fun i => M i) s
  rw [rect,post]
  change readMany _ _ (rectCode M ++ s) = _ at h
  rw [h]
  congr 1; apply Matrix.ext; intro i j
  exact congrFun (getD_ofFn (fun i => M i) i 0) j

def table (d : ℕ) : Reader (List (RatMat d)) := fun w =>
  let t := readNat w
  readMany (rect d d) t.1 (readNat t.2).2

theorem table_pr (d : ℕ) : Primrec (table d) :=
  (many_pr (rect_pr d d)).comp (fst.comp readNat_pr) (snd.comp (readNat_pr.comp (snd.comp readNat_pr)))

@[simp] theorem table_read (A : Table m d) (s : Bits) :
    table d (encode A ++ s) = (List.ofFn A,s) := by
  simp only [table,encode,List.append_assoc,readNat_code]
  exact readMany_code (r := rect d d) (c := rectCode) (v := id) rect_read A s

end Stream

end OpenLoop
end
