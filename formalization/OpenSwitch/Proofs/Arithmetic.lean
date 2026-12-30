module

public import OpenSwitch.Proofs.TestBound

/-!
# Primitive recursive computation with matrices of variable size

The list routines here are total. Their correctness lemmas for rectangular data
justify using them on the rational tables and instructions of the test.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Search

open Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem rat_pow_pr {x : α → ℚ} {n : α → ℕ} (hx : Primrec x) (hn : Primrec n) :
    Primrec fun a => x a ^ n a := by
  refine (nat_iterate (h := fun a b => b * x a) hn (const 1)
    (Primrec₂.mk (rat_mul.comp snd (hx.comp fst)))).of_eq ?_
  intro a
  generalize n a = k
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',ih,pow_succ]

theorem rat_sum_pr : Primrec (List.sum : List ℚ → ℚ) :=
  (list_foldr (h := fun (_ : List ℚ) v => v.1 + v.2)
    Primrec.id (const (0:ℚ)) (Primrec₂.mk (rat_add.comp (fst.comp snd) (snd.comp snd)))).of_eq
      fun l => by induction l <;> simp_all

theorem all_pr {l : α → List β} {p : α → β → Prop} (hl : Primrec l)
    (hp : PrimrecRel p) : PrimrecPred fun x => ∀ y ∈ l x, p x y :=
  hp.swap.forall_mem_list.comp hl Primrec.id

def qsum (n : ℕ) (f : ℕ → ℚ) := (tab n f).sum

theorem qsum_pr {n : α → ℕ} {f : α → ℕ → ℚ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun x => qsum (n x) (f x) := rat_sum_pr.comp (tab_pr hn hf)

theorem qsum_eq (n : ℕ) (f : ℕ → ℚ) :
    qsum n f = ∑ i : Fin n, f i := by rw [qsum,tab_eq,List.sum_ofFn]

def array (d : ℕ) (f : ℕ → ℕ → ℚ) : Rows := tab d fun i => tab d (f i)

theorem array_pr {d : α → ℕ} {f : α → ℕ → ℕ → ℚ} (hd : Primrec d)
    (hf : Primrec fun x : (α × ℕ) × ℕ => f x.1.1 x.1.2 x.2) :
    Primrec fun x => array (d x) (f x) :=
  tab_pr (f := fun x i => tab (d x) (f x i)) hd (Primrec₂.mk
    (tab_pr (f := fun p => f p.1 p.2) (hd.comp fst) (Primrec₂.mk hf)))

theorem array_eq {A : RatMat d} {f : ℕ → ℕ → ℚ} (h : ∀ i j : Fin d, f i j = A i j) :
    array d f = rows A := by simp only [array,tab_eq,h,rows]

def identity (d : ℕ) : Rows := array d fun i j => if i = j then 1 else 0

def product (d : ℕ) (A B : Rows) : Rows :=
  array d fun i j => qsum d fun k => entry A i k * entry B k j

def scaledAdd (d : ℕ) (q : ℚ) (A : Rows) : Rows :=
  array d fun i j => (if i = j then 1 else 0) + q * entry A i j

def magnitude (d : ℕ) (A : Rows) : ℚ := qsum d fun i => qsum d fun j => |entry A i j|

def power (d : ℕ) (A : Rows) (n : ℕ) : Rows :=
  (fun B => product d B A)^[n] (identity d)

theorem identity_pr : Primrec identity := by
  unfold identity
  refine array_pr Primrec.id ?_
  exact Primrec.ite (Primrec.eq.comp (snd.comp fst) snd) (const _) (const _)

variable {D : α → ℕ} {A B : α → Rows} {r : α → ℚ}

theorem product_pr (hd : Primrec D) (ha : Primrec A) (hb : Primrec B) :
    Primrec fun x => product (D x) (A x) (B x) := by
  unfold product
  refine array_pr hd ?_
  refine qsum_pr (hd.comp (fst.comp fst)) (Primrec₂.mk ?_)
  exact rat_mul.comp
    (entry_pr (ha.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) snd)
    (entry_pr (hb.comp (fst.comp (fst.comp fst))) snd (snd.comp fst))

theorem scaledAdd_pr (hd : Primrec D) (hr : Primrec r) (ha : Primrec A) :
    Primrec fun x => scaledAdd (D x) (r x) (A x) := by
  unfold scaledAdd
  refine array_pr hd ?_
  exact rat_add.comp (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd) (const _) (const _))
    (rat_mul.comp (hr.comp (fst.comp fst))
      (entry_pr (ha.comp (fst.comp fst)) (snd.comp fst) snd))

theorem magnitude_pr (hd : Primrec D) (ha : Primrec A) :
    Primrec fun x => magnitude (D x) (A x) := by
  unfold magnitude
  refine qsum_pr hd (Primrec₂.mk ?_)
  refine qsum_pr (hd.comp fst) (Primrec₂.mk ?_)
  exact rat_abs.comp (entry_pr (ha.comp (fst.comp fst)) (snd.comp fst) snd)

theorem power_pr {n : α → ℕ} (hd : Primrec D) (ha : Primrec A) (hn : Primrec n) :
    Primrec fun x => power (D x) (A x) (n x) :=
  nat_iterate (h := fun x B => product (D x) B (A x)) hn (identity_pr.comp hd)
    (Primrec₂.mk (product_pr (hd.comp fst) snd (ha.comp fst)))

@[simp] theorem identity_rows (d : ℕ) : identity d = rows (1 : RatMat d) :=
  array_eq (fun i j => by simp [Matrix.one_apply,Fin.val_inj])

@[simp] theorem product_rows (A B : RatMat d) :
    product d (rows A) (rows B) = rows (A*B) :=
  array_eq fun i j => by simp only [qsum_eq,entry_rows,Matrix.mul_apply]

@[simp] theorem scaledAdd_rows (A : RatMat d) (q : ℚ) :
    scaledAdd d q (rows A) = rows (1 + q • A) :=
  array_eq fun i j => by simp [entry_rows,Matrix.one_apply,Fin.val_inj]

@[simp] theorem magnitude_rows (A : RatMat d) : magnitude d (rows A) = sizeQ A := by
  simp only [magnitude,qsum_eq,entry_rows,sizeQ]

@[simp] theorem power_rows (A : RatMat d) (n : ℕ) : power d (rows A) n = rows (A^n) := by
  unfold power
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ,product_rows]


def mixData (R : RawTable) (v : Mode) : Rows :=
  array R.2.1 fun i j => qsum R.1 fun k =>
    v.2.getD k 0 * entry (R.2.2.getD k []) i j

def genData (u : Control) (R : RawTable) (v : Mode) : Rows :=
  match u with
  | .listed => if v.1 < R.1 then R.2.2.getD v.1 [] else array R.2.1 fun _ _ => 0
  | .hull => mixData R v

theorem mixData_pr : Primrec₂ mixData := by
  apply Primrec₂.mk
  unfold mixData
  refine array_pr (fst.comp (snd.comp fst)) ?_
  have hx := fst (α := RawTable × Mode) (β := ℕ) |>.comp (fst (β := ℕ))
  refine qsum_pr (fst.comp (fst.comp hx)) (Primrec₂.mk ?_)
  have hp := hx.comp (fst (β := ℕ))
  exact rat_mul.comp
    ((list_getD 0).comp ((snd.comp snd).comp hp) snd)
    (entry_pr ((list_getD []).comp ((snd.comp (snd.comp fst)).comp hp) snd)
      (snd.comp (fst.comp fst)) (snd.comp fst))

theorem genData_pr (u : Control) : Primrec₂ (genData u) := by
  cases u with
  | hull => exact mixData_pr
  | listed =>
    apply Primrec₂.mk
    exact Primrec.ite (nat_lt.comp (fst.comp snd) (fst.comp fst))
      ((list_getD []).comp (snd.comp (snd.comp fst)) (fst.comp snd))
      (array_pr (f := fun _ _ _ => 0) (fst.comp (snd.comp fst)) (const _))

@[simp] theorem genData_rows (u : Control) (L : Table m d) (v : Mode) :
    genData u (rawTable L) v = rows (generator L u v) := by
  cases u with
  | listed =>
    simp only [genData,rawTable,generator]
    by_cases h : v.1 < m
    · erw [ite_eq_left h,dite_eq_left h]
      exact getD_ofFn _ ⟨v.1,h⟩ _
    · erw [ite_eq_right h,dite_eq_right h]
      exact array_eq fun _ _ => rfl
  | hull =>
    apply array_eq (d := d)
    intro i j
    simp only [rawTable,qsum_eq,getD_ofFn,entry_rows,generator,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,weights]

theorem wellMode_pr (u : Control) : PrimrecRel fun m v => wellMode m u v := by
  cases u with
  | listed => exact (nat_lt.comp (fst.comp snd) fst).primrecRel
  | hull =>
    have hp : PrimrecPred fun x : ℕ × Mode =>
        (∀ i ∈ List.range x.1, 0 ≤ x.2.2.getD i 0) ∧ qsum x.1 (fun i => x.2.2.getD i 0) = 1 := by
      have ht : Primrec fun p : (ℕ × Mode) × ℕ => p.1.2.2.getD p.2 0 :=
        (list_getD 0).comp (snd.comp (snd.comp fst)) snd
      exact (all_pr (list_range.comp fst) (rat_le.comp (const 0) ht).primrecRel).and
        (Primrec.eq.comp (qsum_pr fst ht.to₂) (const 1))
    refine hp.primrecRel.of_eq ?_
    intro m v
    simp only [wellMode,Simplex,weights,qsum_eq,Rat.cast_nonneg,← Rat.cast_sum,
      List.mem_range]
    exact and_congr (by
      constructor
      · exact fun h i => h i i.isLt
      · exact fun h i hi => h ⟨i,hi⟩) (by norm_cast)

theorem precision_pr : Primrec precision := rat_pow_pr (const _) Primrec.id

theorem timeQ_pr (c : Timing) : Primrec₂ (timeQ c) := by
  cases c with
  | free | dwell => exact (snd.comp snd).to₂
  | grid => exact (rat_mul.comp (rat_natCast.comp (fst.comp snd)) fst).to₂

theorem checkTime_pr (c : Timing) :
    PrimrecPred fun x : ℕ × ℚ × Span => checkTime c x.1 x.2.1 x.2.2 := by
  cases c with
  | free => exact rat_lt.comp (const 0) (snd.comp (snd.comp snd))
  | dwell =>
    exact rat_lt.comp (rat_add.comp (fst.comp snd) (precision_pr.comp fst))
      (snd.comp (snd.comp snd))
  | grid _ l => exact nat_le.comp (const l) (fst.comp (snd.comp snd))

theorem budget_pr {k n l q : α → ℕ} (hk : Primrec k) (hn : Primrec n) (hl : Primrec l)
    (hq : Primrec q) : Primrec fun x => budget (k x) (n x) (l x) (q x) := by
  have hK := rat_natCast.comp hk
  have hδ := rat_add.comp (rat_div.comp (rat_pow_pr hK (const 2)) (rat_natCast.comp hn))
    (rat_mul.comp hK (precision_pr.comp hn))
  exact rat_mul.comp (rat_mul.comp (rat_natCast.comp hq) (rat_mul.comp (rat_natCast.comp hl) hδ))
    (rat_pow_pr (rat_pow_pr (rat_pow_pr (const 3) hk) hl) hq)

end Search
end OpenLoop
end
