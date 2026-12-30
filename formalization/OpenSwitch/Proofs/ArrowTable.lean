module

public import OpenSwitch.Proofs.FiniteTime
public import OpenSwitch.Proofs.GraphRate

/-!
Construct the rational arrow table entry by entry, including variable-size graph inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ : Type} {c : ι → Bits} {n j : ι → ℕ} {G : ∀ i, Graph (n i)}
  {M : ∀ i, RatMat (n i)} {a b : ι → ℚ} {r : ι → RawTable}

def MatrixTime (c : ι → Bits) {n : ι → ℕ} (M : ∀ i, RatMat (n i)) :=
  Works c fun i => rows (M i)

theorem Works.entry {A : ι → Rows} (h : Works c A) (hi : Works c n) (hj : Works c j) :
    Works c fun i => OpenLoop.entry (A i) (n i) (j i) :=
  (h.getD hi (const [])).getD hj (const 0)

namespace MatrixTime
theorem rows (h : MatrixTime c M) : Works c fun i => OpenLoop.rows (M i) := h
theorem len (h : MatrixTime c M) : Works c n := h.rows.length.eq fun _ => List.length_ofFn
theorem along (h : MatrixTime c M) (r : κ → ι) {d : κ → Bits} (hc : Fast d (fun k => c (r k))) :
    MatrixTime d (n := fun k => n (r k)) (fun k => M (r k)) := h.rows.along r hc
theorem get (h : MatrixTime c M) {x y : ∀ i, Fin (n i)}
    (hx : Works c fun i => (x i).val) (hy : Works c fun i => (y i).val) :
    Works c fun i => M i (x i) (y i) :=
  (h.rows.entry hx hy).eq fun _ => entry_rows .. 
theorem make (hn : Works c n)
    (h : ∀ {κ : Type} {e : κ → Bits} (r : κ → ι) (x y : ∀ i, Fin (n (r i))),
      Fast e (fun i => c (r i)) → Works e (fun i => (x i).val) → Works e (fun i => (y i).val) →
      Works e (fun i => M (r i) (x i) (y i))) : MatrixTime c M := by
  refine hn.ofFn (w := fun i j => List.ofFn (M i j)) ?_
  intro d hd hx
  refine (hn.along Sigma.fst hd).ofFn (w := fun i : Stage n => M i.1 i.2) ?_
  intro e he hy
  exact h (e := e) (fun i => i.1.1) (fun i => i.1.2) (fun i => i.2)
    (he.trans (hd.sub Sigma.fst)) (hx.along Sigma.fst he) hy
end MatrixTime

def array {n : ℕ} (M : RatMat n) (a b : ℚ) : Table n (n+1) :=
  fun i => arrow M a b (unit i)

theorem array_entry {n : ℕ} (M : RatMat n) (a b : ℚ) (x : Fin n) (y z : Fin (n+1)) :
    array M a b x y z =
    if y.val < n then
      if z.val < n then (if y.val = z.val then -a else 0)
      else entry (rows M) y.val x.val
    else if z.val < n then (if x.val = z.val then 1 else 0) else -b := by
  induction y using Fin.lastCases <;> induction z using Fin.lastCases <;>
    simp [array,arrow,mul_unit,Matrix.one_apply,unit,Fin.ext_iff]
  split <;> simp

theorem MatrixTime.table (h : MatrixTime c M) (ha : Works c a) (hb : Works c b) :
    TableTime c (m := n) (d := fun i => n i+1) (fun i => array (M i) (a i) (b i)) := by
  refine TableTime.make h.len h.len.succ ?_
  intro κ d r x y z hd hx hy hz
  have hn := h.len.along r hd
  have hw := (h.rows.along r hd).entry hy hx
  exact ((hy.lt hn).ite ((hz.lt hn).ite ((hy.same hz).ite (ha.along r hd).qneg
    (Works.const 0)) hw) ((hz.lt hn).ite ((hx.same hz).ite (Works.const 1)
      (Works.const 0)) (hb.along r hd).qneg)).eq fun _ => (array_entry ..).symm

theorem GraphTime.matrix (h : GraphTime c G) :
    MatrixTime c (n := n) (fun i => graphM (G i)) := by
  refine MatrixTime.make h.len ?_
  intro κ d r x y hd hx hy
  have hg := (h.along r hd).get (x := x) (y := y) hx hy
  have he : Tests d (fun i => x i = y i) := (hx.same hy).iff fun _ => Fin.ext_iff.symm
  exact (he.or hg.truth).ite (Works.const 1) (Works.const 0)

theorem GraphTime.table (h : GraphTime c G) (hj : Works c j) :
    TableTime c (m := n) (d := fun i => n i+1) (fun i => graphTable (G i) (j i)) :=
  h.matrix.table (Works.const 1) ((Works.const 1).qdiv ((Works.natRat hj.bin).qsub (Works.const 1)))

end OpenLoop.Timed
end
