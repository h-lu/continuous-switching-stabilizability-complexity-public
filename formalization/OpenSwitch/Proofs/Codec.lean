module

public import OpenSwitch.Proofs.Rational

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OpenLoop
open Primrec
variable {m d n : ℕ}

/-! ## Self-delimiting primitives -/

theorem bits_pr : Primrec Nat.bits := by
  refine single_call Nat.bits (m := id) (p := fun n => n = 0) (base := fun _ => [])
    (next := Nat.div2) (step := fun n xs => n.bodd :: xs) Primrec.id
    (Primrec.eq.comp Primrec.id (const 0)) (const _) nat_div2
    (Primrec₂.mk (list_cons.comp (nat_bodd.comp fst) snd)) ?_ ?_
  · intro n hn
    rw [Nat.div2_val]
    exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
  · intro n
    split
    · next h => simp [h]
    · next h =>
      have hn : n.div2 = 0 → n.bodd = true := by
        intro he
        have hi := Nat.bit_bodd_div2 n
        rw [he] at hi
        cases hb : n.bodd with
        | true => rfl
        | false => rw [hb] at hi; exact (h hi.symm).elim
      exact (congrArg Nat.bits (Nat.bit_bodd_div2 n)).symm.trans (Nat.bits_append_bit _ _ hn)

theorem frame_pr : Primrec frame := by
  have h : Primrec fun n : ℕ => List.replicate n true :=
    (list_map (g := fun _ _ => true) list_range (Primrec₂.const _)).of_eq fun n => by
      simp [List.map_const']
  exact list_append.comp (list_append.comp (h.comp list_length) (const [false])) Primrec.id

theorem natCode_pr : Primrec natCode := frame_pr.comp bits_pr

theorem intCode_pr : Primrec intCode := by
  have h : PrimrecPred fun z : ℤ => z < 0 :=
    int_nonneg.not.of_eq fun _ => not_le
  exact list_append.comp (list_cons.comp h.decide (const [])) (natCode_pr.comp int_natAbs)

theorem ratCode_pr : Primrec ratCode :=
  list_append.comp (intCode_pr.comp rat_num) (natCode_pr.comp rat_den)

def unbits (s : Bits) : ℕ := s.foldr Nat.bit 0

theorem unbits_pr : Primrec unbits := by
  have hb : Primrec₂ Nat.bit := by
    refine (Primrec.cond fst (nat_add.comp (nat_mul.comp (const 2) snd) (const 1))
      (nat_mul.comp (const 2) snd)).to₂.of_eq ?_
    intro b n
    cases b <;> rfl
  exact list_foldr (h := fun _ v => Nat.bit v.1 v.2) Primrec.id (const _)
    (Primrec₂.mk (hb.comp (fst.comp snd) (snd.comp snd)))

@[simp] theorem unbits_bits (n : ℕ) : unbits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [unbits]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    exact congrArg (Nat.bit b) ih

def readNat (s : Bits) : ℕ × Bits :=
  let n := (s.takeWhile id).length
  let r := s.drop (n+1)
  (unbits (r.take n),r.drop n)

theorem readNat_pr : Primrec readNat := by
  have hn := list_length.comp (list_takeWhile (Primrec.id (α := Bool)))
  have hr := list_drop.comp (Primrec.succ.comp hn) Primrec.id
  exact (unbits_pr.comp (list_take.comp hn hr)).pair (list_drop.comp hn hr)

@[simp] theorem readNat_code (n : ℕ) (s : Bits) : readNat (natCode n ++ s) = (n,s) := by
  have h (w : Bits) : (frame w ++ s).takeWhile id = List.replicate w.length true := by
    simp only [frame,List.append_assoc]
    rw [List.takeWhile_append_of_pos (by simp)]
    simp
  have h' (w : Bits) : (frame w ++ s).drop (w.length + 1) = w ++ s := by
    simp only [frame,List.append_assoc]
    have he := List.drop_left (l₁ := List.replicate w.length true) (l₂ := [false] ++ (w ++ s))
    rw [List.length_replicate] at he
    rw [← List.drop_drop,he]
    rfl
  simp [readNat,natCode,h,h']

def readInt (s : Bits) : ℤ × Bits :=
  let r := readNat s.tail
  (bif s.headI then -(r.1 : ℤ) else (r.1:ℤ),r.2)

theorem readInt_pr : Primrec readInt := by
  have hr := readNat_pr.comp list_tail
  have hv := int_natCast.comp (fst.comp hr)
  exact (Primrec.cond list_headI (int_neg.comp hv) hv).pair (snd.comp hr)

@[simp] theorem readInt_code (z : ℤ) (s : Bits) : readInt (intCode z ++ s) = (z,s) := by
  simp only [readInt,intCode,List.cons_append,List.tail_cons,
    List.headI_cons]
  by_cases hz : z < 0
  · simp [hz,abs_of_neg]
  · simp [hz,abs_of_nonneg (not_lt.mp hz)]

def readRat (s : Bits) : ℚ × Bits :=
  let a := readInt s
  let b := readNat a.2
  (mkRat a.1 b.1,b.2)

theorem readRat_pr : Primrec readRat := by
  have hb := readNat_pr.comp (snd.comp readInt_pr)
  exact (rat_mk.comp (fst.comp readInt_pr) (fst.comp hb)).pair (snd.comp hb)

@[simp] theorem readRat_code (q : ℚ) (s : Bits) : readRat (ratCode q ++ s) = (q,s) := by
  simp only [readRat,ratCode,List.append_assoc,readInt_code,readNat_code,
    Rat.mkRat_eq_divInt, Rat.num_divInt_den]

@[simp] theorem readRat_alone (q : ℚ) : readRat (ratCode q) = (q,[]) := by
  simpa using readRat_code q []

theorem EffectiveRat.iff {q : ℕ → ℚ} : EffectiveRat q ↔ Computable q := by
  refine ⟨fun h => ?_,fun h => ratCode_pr.to_comp.comp h⟩
  exact ((fst.comp readRat_pr).to_comp.comp h).of_eq fun n => by simp



/-! ## Rectangular data of variable dimensions -/

def readMore {α : Type} (r : Bits → α × Bits) (z : List α × Bits) : List α × Bits :=
  (z.1 ++ [(r z.2).1], (r z.2).2)

def readMany {α : Type} (r : Bits → α × Bits) (n : ℕ) (s : Bits) : List α × Bits :=
  (readMore r)^[n] ([],s)

theorem readMany_pr {α β : Type} [Primcodable α] [Primcodable β]
    {r : β → Bits → α × Bits} {n : β → ℕ} {s : β → Bits}
    (hr : Primrec₂ r) (hn : Primrec n) (hs : Primrec s) :
    Primrec fun x => readMany (r x) (n x) (s x) := by
  refine nat_iterate (h := fun x => readMore (r x)) hn ((const []).pair hs) ?_
  apply Primrec₂.mk
  have h := hr.comp (Primrec.fst (β := List α × Bits)) (snd.comp snd)
  exact (list_concat.comp (fst.comp snd) (fst.comp h)).pair (snd.comp h)

theorem readMany_code {α β : Type} {r : Bits → α × Bits} {c : β → Bits} {v : β → α}
    (h : ∀ b s, r (c b ++ s) = (v b,s)) (xs : Fin n → β) (s : Bits) :
    readMany r n ((List.ofFn fun i => c (xs i)).flatten ++ s) =
      (List.ofFn fun i => v (xs i),s) := by
  suffices ∀ w, (readMore r)^[n] (w,(List.ofFn fun i => c (xs i)).flatten ++ s) =
      (w ++ List.ofFn fun i => v (xs i),s) by simpa [readMany] using this []
  induction n with
  | zero => simp
  | succ n ih =>
    intro w
    rw [Function.iterate_succ_apply, List.ofFn_succ,List.flatten_cons,List.append_assoc]
    simp only [readMore,h]
    rw [ih, List.ofFn_succ, List.append_assoc]
    rfl

abbrev Rows := List (List ℚ)
abbrev Entries := List Rows
abbrev RawTable := ℕ × ℕ × Entries

def rows (M : RatMat d) : Rows := List.ofFn fun i => List.ofFn (M i)
def rawTable (L : Table m d) : RawTable := (m,d,List.ofFn fun i => rows (L i))

def readRows (d : ℕ) : Bits → Rows × Bits := readMany (readMany readRat d) d
def parse (s : Bits) : RawTable :=
  let u := readNat s
  let v := readNat u.2
  (u.1,v.1,(readMany (readRows v.1) u.1 v.2).1)

theorem readRows_pr : Primrec₂ readRows := by
  apply Primrec₂.mk
  exact readMany_pr (r := fun p : ℕ × Bits => readMany readRat p.1)
    (Primrec₂.mk (readMany_pr (r := fun _ => readRat)
      (Primrec₂.mk (readRat_pr.comp snd)) (fst.comp fst) snd)) fst snd

theorem parse_pr : Primrec parse := by
  have hv := readNat_pr.comp (snd.comp readNat_pr)
  have hd := fst.comp hv
  have hm := fst.comp readNat_pr
  exact hm.pair (hd.pair (fst.comp (readMany_pr (r := fun x => readRows (readNat
    (readNat x).2).1) (Primrec₂.mk (readRows_pr.comp (hd.comp fst) snd))
    hm (snd.comp hv))))

theorem readRows_code (M : RatMat d) (s : Bits) : readRows d (rectCode M ++ s) = (rows M,s) := by
  exact readMany_code (v := List.ofFn) (c := fun f : Fin d → ℚ =>
    (List.ofFn fun i => ratCode (f i)).flatten)
    (fun f => readMany_code (v := id) readRat_code f) (fun i => M i) s

@[simp] theorem parse_code (L : Table m d) : parse (encode L) = rawTable L := by
  have h := readMany_code (n := m) (v := rows) (c := rectCode)
    (fun M : RatMat d => readRows_code M) L []
  rw [List.append_nil] at h
  simp only [parse,encode,List.append_assoc,readNat_code,h,rawTable]

theorem rows_injective : Function.Injective (rows (d := d)) := by
  intro A B h
  have e := List.ofFn_injective h
  exact Matrix.ext fun i j => congrFun (List.ofFn_injective (congrFun e i)) j

theorem encode_inj {L : Table m d} {R : Table m d} (h : encode L = encode R) : L = R := by
  have e := congrArg parse h
  simp only [parse_code,rawTable,Prod.mk.injEq,true_and] at e
  exact funext fun i => rows_injective (congrFun (List.ofFn_injective e) i)

theorem encode_shape {k l : ℕ} {L : Table m d} {R : Table k l} (h : encode L = encode R) :
    m = k ∧ d = l := by
  have e := congrArg parse h
  simp only [parse_code,rawTable,Prod.mk.injEq] at e
  exact ⟨e.1,e.2.1⟩

theorem language_encode (P : Problem) (L : Table m d) (hm : 0 < m) (hd : 0 < d) :
    language P (encode L) ↔ P m d L := by
  constructor
  · rintro ⟨k,l,R,_,_,he,h⟩
    obtain ⟨rfl,rfl⟩ := encode_shape he
    rwa [encode_inj he]
  · exact fun h => ⟨m,d,L,hm,hd,rfl,h⟩

def putList {α : Type} (c : α → Bits) (l : List α) : Bits := (l.map c).flatten

theorem putList_pr {α : Type} [Primcodable α] {c : α → Bits} (h : Primrec c) :
    Primrec (putList c) :=
  list_flatten.comp (list_map (g := fun _ => c) Primrec.id (Primrec₂.mk (h.comp snd)))

def put (R : RawTable) : Bits :=
  natCode R.1 ++ natCode R.2.1 ++ putList (putList (putList ratCode)) R.2.2

theorem put_pr : Primrec put :=
  list_append.comp (list_append.comp (natCode_pr.comp fst)
    (natCode_pr.comp (fst.comp snd)))
    ((putList_pr (putList_pr (putList_pr ratCode_pr))).comp (snd.comp snd))

@[simp] theorem put_raw (L : Table m d) : put (rawTable L) = encode L := by
  simp only [put,rawTable,rows,putList,encode,rectCode,List.map_ofFn,Function.comp_def]

def tab {α : Type} (n : ℕ) (f : ℕ → α) : List α := (List.range n).map f

theorem tab_pr {α β : Type} [Primcodable α] [Primcodable β]
    {n : β → ℕ} {f : β → ℕ → α} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun x => tab (n x) (f x) := list_map (list_range.comp hn) hf

theorem tab_eq {α : Type} (f : ℕ → α) :
    tab n f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem
  · simp [tab]
  · intro i h h'
    simp [tab]

@[simp] theorem getD_ofFn {α : Type} (f : Fin n → α) (i : Fin n) (a : α) :
    (List.ofFn f).getD i.val a = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

def entry (A : Rows) (i j : ℕ) : ℚ := (A.getD i []).getD j 0

@[simp] theorem entry_rows (A : RatMat d) (i j : Fin d) :
    entry (rows A) i.val j.val = A i j := by simp [entry,rows]

theorem entry_pr {α : Type} [Primcodable α] {A : α → Rows} {i j : α → ℕ}
    (ha : Primrec A) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => entry (A x) (i x) (j x) :=
  (list_getD 0).comp ((list_getD []).comp ha hi) hj

end OpenLoop
end
