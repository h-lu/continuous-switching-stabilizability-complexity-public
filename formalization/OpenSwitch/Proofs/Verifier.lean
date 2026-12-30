module

public import OpenSwitch.Proofs.Arithmetic

/-!
# Search on binary inputs

The dimension and shape used for arithmetic come from the input. The test
re-encodes the table and compares every bit, including the end of the string.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

theorem re_exists {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    {P : α → β → Prop} (h : ComputablePred fun x : α × β => P x.1 x.2) :
    REPred (fun a => ∃ b, P a b) := by
  let r (n : ℕ) := (Encodable.decode (α := β) n).getD default
  have hr : Primrec r := Primrec.option_getD_default.comp Primrec.decode
  have hp : Computable (fun p : α × ℕ => decide (P p.1 (r p.2))) :=
    h.decide.comp (Computable.fst.pair (hr.to_comp.comp Computable.snd))
  have hf : Partrec (fun a => Nat.rfind fun n => Part.some (decide (P a (r n)))) :=
    Partrec.rfind hp.partrec
  refine hf.dom_re.of_eq ?_
  intro a
  erw [Nat.rfind_dom]
  simp only [Part.mem_some_iff,eq_comm (a := true),decide_eq_true_eq,
    Part.some_dom, implies_true,and_true]
  exact ⟨fun ⟨i,h⟩ => ⟨r i,h⟩,fun ⟨b,h⟩ => ⟨Encodable.encode b,by simpa [r] using h⟩⟩

namespace Search

open Primrec

def recover (R : RawTable) : Table R.1 R.2.1 :=
  fun i => Matrix.of fun j k => entry (R.2.2.getD i.val []) j.val k.val

def canonical (R : RawTable) : RawTable := rawTable (recover R)

@[simp] theorem recover_raw (L : Table m d) : recover (rawTable L) = L := by
  ext i j k
  change entry ((List.ofFn fun l => rows (L l)).getD i.val []) j.val k.val = L i j k
  erw [getD_ofFn,entry_rows]

theorem canonical_pr : Primrec canonical := by
  let f (R : RawTable) (i : ℕ) := array R.2.1 (entry (R.2.2.getD i []))
  have h : Primrec₂ f := by
    apply Primrec₂.mk
    refine array_pr (fst.comp (snd.comp fst)) ?_
    exact entry_pr (((list_getD []).comp (snd.comp (snd.comp fst)) snd).comp
      (fst.comp fst)) (snd.comp fst) snd
  refine (fst.pair ((fst.comp snd).pair (tab_pr fst h))).of_eq ?_
  intro R
  simp only [tab_eq,canonical,rawTable,f,array,rows,recover]
  rfl

def eulerData (u : Control) (c : Timing) (R : RawTable) (n : ℕ) (b : ℚ) (a : Instr) : Rows :=
  power R.2.1 (scaledAdd R.2.1 (timeQ c b a.1/n) (genData u R a.2)) n

def approxData (u : Control) (c : Timing) (R : RawTable) (n : ℕ) (b : ℚ) (s : Script) :=
  s.foldr (fun a Y => product R.2.1 Y (eulerData u c R n b a)) (identity R.2.1)

def loadData (u : Control) (c : Timing) (R : RawTable) (b : ℚ) (a : Instr) :=
  (|timeQ c b a.1| + a.1.1) * magnitude R.2.1 (genData u R a.2)

variable {α : Type} [Primcodable α] {R : α → RawTable} {N k q : α → ℕ}
  {b : α → ℚ} {a : α → Instr} {s : α → Script}

theorem eulerData_pr (u : Control) (c : Timing) (hR : Primrec R) (hN : Primrec N)
    (hb : Primrec b) (ha : Primrec a) :
    Primrec fun x => eulerData u c (R x) (N x) (b x) (a x) := by
  have hd := fst.comp (snd.comp hR)
  exact power_pr hd (scaledAdd_pr hd (rat_div.comp ((timeQ_pr c).comp hb (fst.comp ha))
    (rat_natCast.comp hN)) ((genData_pr u).comp hR (snd.comp ha))) hN

theorem approxData_pr (u : Control) (c : Timing) (hR : Primrec R) (hN : Primrec N)
    (hb : Primrec b) (hs : Primrec s) :
    Primrec fun x => approxData u c (R x) (N x) (b x) (s x) := by
  have hd := fst.comp (snd.comp hR)
  exact list_foldr (h := fun x v => product (R x).2.1 v.2 (eulerData u c (R x) (N x) (b x) v.1))
    hs (identity_pr.comp hd)
    (Primrec₂.mk (product_pr (hd.comp fst) (snd.comp snd)
      (eulerData_pr u c (hR.comp fst) (hN.comp fst) (hb.comp fst) (fst.comp snd))))

theorem loadData_pr (u : Control) (c : Timing) (hR : Primrec R)
    (hb : Primrec b) (ha : Primrec a) :
    Primrec fun x => loadData u c (R x) (b x) (a x) :=
  rat_mul.comp
    (rat_add.comp (rat_abs.comp ((timeQ_pr c).comp hb (fst.comp ha)))
      (rat_natCast.comp (fst.comp (fst.comp ha))))
    (magnitude_pr (fst.comp (snd.comp hR)) ((genData_pr u).comp hR (snd.comp ha)))

@[simp] theorem approxData_raw (u : Control) (c : Timing) (L : Table m d) (n : ℕ)
    (b : ℚ) (s : Script) :
    approxData u c (rawTable L) n b s = rows (approxQ L u c n b s) := by
  induction s with
  | nil => exact identity_rows d
  | cons a s ih =>
    have he : eulerData u c (rawTable L) n b a =
        rows (eulerQ c n b a.1 (generator L u a.2)) := by
      unfold eulerData
      rw [genData_rows]
      exact (congrArg (fun Y => power d Y n)
        (scaledAdd_rows _ (timeQ c b a.1/n))).trans (power_rows _ _)
    change product d (approxData _ _ _ _ _ _) (eulerData _ _ _ _ _ _) = _
    rw [ih,he,product_rows]
    rfl

@[simp] theorem loadData_raw (u : Control) (c : Timing) (L : Table m d) (b : ℚ) (a : Instr) :
    loadData u c (rawTable L) b a = loadQ c b a.1 (generator L u a.2) := by
  unfold loadData
  erw [genData_rows,magnitude_rows]
  rfl

def Limit (k : Option ℕ) (s : Script) : Prop :=
  match k with
  | none => True
  | some l => s.length ≤ l

def check (u : Control) (c : Timing) (R : RawTable) (b : ℚ) (s : Script)
    (n K q : ℕ) : Prop :=
  0 < n ∧ 0 < q ∧ s ≠ [] ∧
  (∀ a ∈ s, checkTime c n b a.1 ∧ wellMode R.1 u a.2) ∧
  (∀ a ∈ s, loadData u c R b a ≤ K) ∧
  magnitude R.2.1 (power R.2.1 (approxData u c R n b s) q) + budget K n s.length q < 1

theorem check_pr (u : Control) (c : Timing) (hR : Primrec R) (hb : Primrec b)
    (hs : Primrec s) (hN : Primrec N) (hk : Primrec k) (hq : Primrec q) :
    PrimrecPred fun x => check u c (R x) (b x) (s x) (N x) (k x) (q x) := by
  have hd := fst.comp (snd.comp hR)
  refine (nat_lt.comp (const 0) hN).and ((nat_lt.comp (const 0) hq).and
    ((Primrec.eq.comp hs (const [])).not.and (PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_))))
  · apply all_pr hs
    exact ((checkTime_pr c).comp ((hN.comp fst).pair
      ((hb.comp fst).pair (fst.comp snd)))).and ((wellMode_pr u).comp
        ((fst.comp hR).comp fst) (snd.comp snd)) |>.primrecRel
  · exact all_pr hs (rat_le.comp (loadData_pr u c (hR.comp fst) (hb.comp fst) snd)
      ((rat_natCast.comp hk).comp fst)).primrecRel
  · exact rat_lt.comp (rat_add.comp
      (magnitude_pr hd (power_pr hd (approxData_pr u c hR hN hb hs) hq))
      (budget_pr hk hN (list_length.comp hs) hq)) (const 1)


section Correctness

variable {z : ℕ → ℚ} {c : Timing} {s : Script} {L : Table m d} {u : Control}

theorem check_raw (b : ℚ) (K q : ℕ) :
    check u c (rawTable L) b s n K q ↔
      0 < n ∧ 0 < q ∧ s ≠ [] ∧
      (∀ a ∈ s, checkTime c n b a.1 ∧ wellMode m u a.2) ∧
      Enclosed L u c b K s ∧ Small L u c n b s K q := by
  unfold check
  simp only [loadData_raw,approxData_raw]
  erw [power_rows,magnitude_rows]
  rfl

theorem success_iff_check [NeZero d] (hz : Name c z) :
    Success L u c s ↔ ∃ n K q, check u c (rawTable L) (z n) s n K q := by
  simp only [check_raw]
  constructor
  · rintro ⟨hw,hne,h⟩
    obtain ⟨K,q,hq,hok⟩ := hz.complete h
    have ht : ∀ᶠ n in atTop, ∀ a ∈ s, checkTime c n (z n) a.1 ∧ wellMode m u a.2 := by
      apply (eventually_all_finite s.finite_toSet).mpr
      exact fun a ha => (hz.eventually_time (hw a ha).1).and (.of_forall fun _ => (hw a ha).2)
    obtain ⟨n,hn,ht',hk⟩ := ((eventually_gt_atTop 0).and (ht.and hok)).exists
    exact ⟨n,K,q,hn,hq,hne,ht',hk⟩
  · rintro ⟨n,K,q,hn,hq,hne,ht,hk,h⟩
    exact ⟨fun a ha => ⟨hz.time_valid (ht a ha).1,(ht a ha).2⟩,hne,hz.sound hn hq hk h⟩

end Correctness

abbrev Witness := Script × ℕ × ℕ × ℕ

def verify (u : Control) (c : Timing) (k : Option ℕ) (w : Bits) (y : Witness) (b : ℚ) : Prop :=
  let R := canonical (parse w)
  w = put R ∧ 0 < R.1 ∧ 0 < R.2.1 ∧ Limit k y.1 ∧
    check u c R b y.1 y.2.1 y.2.2.1 y.2.2.2

theorem limit_pr (k : Option ℕ) : PrimrecPred (Limit k) := by
  cases k with
  | none => exact (Primrec.eq.comp (const 0) (const 0)).of_eq fun _ => by simp [Limit]
  | some k => exact nat_le.comp list_length (const k)

theorem verify_pr (u : Control) (c : Timing) (k : Option ℕ) :
    PrimrecPred (fun x : (Bits × Witness) × ℚ => verify u c k x.1.1 x.1.2 x.2) := by
  have hw : Primrec (fun x : (Bits × Witness) × ℚ => x.1.1) := fst.comp fst
  have hy : Primrec (fun x : (Bits × Witness) × ℚ => x.1.2) := snd.comp fst
  have hR := canonical_pr.comp (parse_pr.comp hw)
  exact (Primrec.eq.comp hw (put_pr.comp hR)).and
    ((nat_lt.comp (const 0) (fst.comp hR)).and
      ((nat_lt.comp (const 0) (fst.comp (snd.comp hR))).and
        (((limit_pr k).comp (fst.comp hy)).and
          (check_pr u c hR snd (fst.comp hy) (fst.comp (snd.comp hy))
            (fst.comp (snd.comp (snd.comp hy))) (snd.comp (snd.comp (snd.comp hy)))))))

def test (z : ℕ → ℚ) (u : Control) (c : Timing) (k : Option ℕ) (w : Bits) (y : Witness) : Prop :=
  verify u c k w y (z y.2.1)

theorem test_re {z : ℕ → ℚ} (hz : Computable z) (u : Control) (c : Timing) (k : Option ℕ) :
    REPred (fun w => ∃ y, test z u c k w y) := by
  apply re_exists
  have h : Computable fun x : Bits × Witness => (x,z x.2.2.1) :=
    Computable.id.pair (hz.comp (fst.comp (snd.comp snd)).to_comp)
  exact ((verify_pr u c k).decide.to_comp.comp h).computablePred

def selected (u : Control) (c : Timing) : Option ℕ → Problem
  | none => switching u c
  | some k => bounded u c k

theorem selected_iff {L : Table m d} {u : Control} {c : Timing} [NeZero d]
    (hm : 0 < m) (hc : ValidClock c) (k : Option ℕ) :
    selected u c k m d L ↔ ∃ s, Success L u c s ∧ Limit k s := by
  cases k with
  | none => simpa [Limit,selected,switching] using (stable_iff_success (L := L) (u := u) hm hc)
  | some k => exact pieces_iff_success hm hc

theorem selected_re (u : Control) {c : Timing} (hc : ValidClock c) (he : EffectiveClock c)
    (k : Option ℕ) : REPred (language (selected u c k)) := by
  obtain ⟨z,hcomp,hz⟩ := name_exists he
  refine (test_re hcomp u c k).of_eq ?_
  intro w
  constructor
  · rintro ⟨⟨s,n,K,q⟩,hw,hm,hd,hl,h⟩
    let L := recover (parse w)
    let : NeZero (parse w).2.1 := ⟨(show 0 < (parse w).2.1 from hd).ne'⟩
    refine ⟨_,_,L,hm,hd,hw.trans (put_raw L),(selected_iff hm hc k).mpr ?_⟩
    exact ⟨s,(success_iff_check hz).mpr ⟨n,K,q,h⟩,hl⟩
  · rintro ⟨m,d,L,hm,hd,rfl,h⟩
    let : NeZero d := ⟨hd.ne'⟩
    obtain ⟨s,hs,hl⟩ := (selected_iff hm hc k).mp h
    obtain ⟨n,K,q,h⟩ := (success_iff_check hz).mp hs
    refine ⟨(s,n,K,q),?_⟩
    unfold test verify
    rw [parse_code,show canonical (rawTable L) = rawTable L by
      exact congrArg rawTable (recover_raw L)]
    exact ⟨(put_raw L).symm,hm,hd,hl,h⟩

end Search
end OpenLoop
end
