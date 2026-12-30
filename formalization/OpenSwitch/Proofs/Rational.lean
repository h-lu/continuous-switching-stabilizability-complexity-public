module

public import Statement
public import OpenSwitch.Vendor.Hilbert10.Internal.ForMathlib.PrimrecInt

/-!
# Primitive recursive arithmetic for reduced rational codes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace Primrec

theorem single_call {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    (f : α → β) {m : α → ℕ} {p : α → Prop} [DecidablePred p]
    {base : α → β} {next : α → α} {step : α → β → β}
    (hm : Primrec m) (hp : PrimrecPred p) (hb : Primrec base) (hn : Primrec next)
    (hs : Primrec₂ step) (hdec : ∀ a, ¬ p a → m (next a) < m a)
    (hrec : ∀ a, f a = if p a then base a else step a (f (next a))) : Primrec f := by
  refine nat_omega_rec' f (l := fun a => if p a then [] else [next a])
    (g := fun a v => some (if p a then base a else step a v.headI))
    hm (ite hp (const []) (list_cons.comp hn (const [])))
    (Primrec₂.mk (option_some.comp (ite (hp.comp fst) (hb.comp fst)
      (hs.comp fst (list_headI.comp snd))))) ?_ ?_
  · intro a b h
    by_cases ha : p a
    · simp [ha] at h
    · simp [ha] at h
      subst b
      exact hdec _ ha
  · intro a
    rw [hrec a]
    by_cases h : p a <;> simp [h]

theorem nat_gcd : Primrec₂ Nat.gcd := by
  refine Primrec₂.mk (single_call _ (m := Prod.fst) (p := fun a => a.1 = 0)
    (base := Prod.snd) (next := fun a => (a.2 % a.1,a.1)) (step := fun _ r => r)
    fst (Primrec.eq.comp fst (const _)) snd ((nat_mod.comp snd fst).pair fst) Primrec₂.right ?_ ?_)
  · exact fun _ h => Nat.mod_lt _ (Nat.pos_of_ne_zero h)
  · rintro ⟨a,b⟩
    dsimp
    split
    · next h => rw [h,Nat.gcd_zero_left]
    · exact Nat.gcd_rec a b

theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine (int_subNat.comp
    (nat_add.comp (int_toNat.comp fst) (int_toNat.comp snd))
    (nat_add.comp (int_toNat.comp (int_neg.comp fst)) (int_toNat.comp (int_neg.comp snd)))
    ).to₂.of_eq ?_
  intro a b
  omega

theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (int_add.comp fst (int_neg.comp snd)).to₂.of_eq fun _ _ => (sub_eq_add_neg _ _).symm

theorem int_div_nat : Primrec₂ fun (a : ℤ) (b : ℕ) => a / (b : ℤ) := by
  have h : Primrec fun p : ℤ × ℕ =>
      if p.2 = 0 then (0:ℤ) else
      if 0 ≤ p.1 then ((p.1.toNat / p.2 : ℕ) : ℤ)
      else -((((p.1.natAbs-1)/p.2 : ℕ) : ℤ) + 1) :=
    ite (Primrec.eq.comp snd (const 0)) (const 0)
      (ite (int_nonneg.comp fst) (int_natCast.comp (nat_div.comp (int_toNat.comp fst) snd))
        (int_neg.comp (int_add.comp (int_natCast.comp
          (nat_div.comp (nat_sub.comp (int_natAbs.comp fst) (const 1)) snd)) (const 1))))
  refine h.to₂.of_eq ?_
  intro a b
  cases b with
  | zero => simp
  | succ b =>
    cases a with
    | ofNat a => simp [Int.natCast_ediv]
    | negSucc a => rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega), Int.negSucc_ediv_ofNat_succ]
                   rfl

end Primrec

namespace OpenLoop

def ratPair (x : ℤ × ℕ) : Prop := 0 < x.2 ∧ x.1.natAbs.Coprime x.2

theorem ratPair_pr : PrimrecPred ratPair :=
  (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).and
    (Primrec.eq.comp (Primrec.nat_gcd.comp (Primrec.int_natAbs.comp Primrec.fst)
      Primrec.snd) (Primrec.const 1))

instance (x : ℤ × ℕ) : Decidable (ratPair x) := by unfold ratPair; infer_instance

def ratPairEquiv : ℚ ≃ Subtype ratPair where
  toFun x := ⟨(x.num,x.den),x.pos,x.reduced⟩
  invFun x := ⟨x.val.1,x.val.2,x.property.1.ne',x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

scoped instance pairCode : Primcodable (Subtype ratPair) := Primcodable.subtype ratPair_pr
scoped instance ratPrim : Primcodable ℚ := Primcodable.ofEquiv _ ratPairEquiv

theorem rat_pr_iff {α : Type} [Primcodable α] (f : α → ℚ) :
    Primrec f ↔ Primrec (fun a => (f a).num) ∧ Primrec (fun a => (f a).den) := by
  rw [← Primrec.of_equiv_iff ratPairEquiv, ← Primrec.subtype_val_iff (hp := ratPair_pr)]
  exact ⟨fun h => ⟨Primrec.fst.comp h,Primrec.snd.comp h⟩,fun h => h.1.pair h.2⟩

end OpenLoop


namespace Primrec
open OpenLoop

theorem rat_num : Primrec Rat.num := ((rat_pr_iff id).mp Primrec.id).1
theorem rat_den : Primrec Rat.den := ((rat_pr_iff id).mp Primrec.id).2

theorem rat_mk : Primrec₂ mkRat := by
  apply Primrec₂.mk
  apply (rat_pr_iff _).mpr
  constructor
  · simp only [Rat.num_mkRat]
    exact ite (Primrec.eq.comp snd (const 0)) (const 0) (int_div_nat.comp fst
      (nat_gcd.comp snd (int_natAbs.comp fst)))
  · simp only [Rat.den_mkRat]
    exact ite (Primrec.eq.comp snd (const 0)) (const 1) (nat_div.comp snd
      (nat_gcd.comp snd (int_natAbs.comp fst)))

theorem rat_natCast : Primrec ((↑) : ℕ → ℚ) :=
  (rat_mk.comp int_natCast (const 1)).of_eq fun n => by simp [Rat.mkRat_eq_div]

theorem rat_intCast : Primrec ((↑) : ℤ → ℚ) :=
  (rat_mk.comp Primrec.id (const 1)).of_eq fun n => by simp [Rat.mkRat_eq_div]

theorem rat_mul : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) :=
  (rat_mk.comp (int_mul.comp (rat_num.comp fst) (rat_num.comp snd))
    (nat_mul.comp (rat_den.comp fst) (rat_den.comp snd))).to₂.of_eq fun a b =>
      (Rat.mul_eq_mkRat a b).symm

theorem rat_add : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  refine (rat_mk.comp (int_add.comp
    (int_mul.comp (rat_num.comp fst) (int_natCast.comp (rat_den.comp snd)))
    (int_mul.comp (rat_num.comp snd) (int_natCast.comp (rat_den.comp fst))))
    (nat_mul.comp (rat_den.comp fst) (rat_den.comp snd))).to₂.of_eq ?_
  intro a b
  rw [Rat.add_def, Rat.normalize_eq_mkRat]

theorem rat_sub : Primrec₂ ((· - ·) : ℚ → ℚ → ℚ) := by
  refine (rat_mk.comp (int_sub.comp
    (int_mul.comp (rat_num.comp fst) (int_natCast.comp (rat_den.comp snd)))
    (int_mul.comp (rat_num.comp snd) (int_natCast.comp (rat_den.comp fst))))
    (nat_mul.comp (rat_den.comp fst) (rat_den.comp snd))).to₂.of_eq ?_
  intro a b
  rw [Rat.sub_def, Rat.normalize_eq_mkRat]

theorem rat_neg : Primrec ((-·) : ℚ → ℚ) :=
  (rat_sub.comp (const 0) Primrec.id).of_eq fun _ => zero_sub _

theorem rat_inv : Primrec ((·⁻¹) : ℚ → ℚ) := by
  refine (rat_mk.comp (ite (int_nonneg.comp rat_num) (int_natCast.comp rat_den)
    (int_neg.comp (int_natCast.comp rat_den))) (int_natAbs.comp rat_num)).of_eq ?_
  intro a
  rw [Rat.mkRat_eq_divInt,Rat.inv_def]
  split
  · next h => rw [Int.natAbs_of_nonneg h]
  · next h =>
    rw [← Rat.divInt_neg, Int.natCast_natAbs,abs_of_neg (not_le.mp h),neg_neg]

theorem rat_div : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ) :=
  (rat_mul.comp fst (rat_inv.comp snd)).to₂.of_eq fun a b => (Rat.div_def a b).symm

theorem rat_le : PrimrecRel ((· ≤ ·) : ℚ → ℚ → Prop) := by
  exact (int_nonneg.comp (rat_num.comp (rat_sub.comp snd fst))).primrecRel.of_eq fun a b =>
    Rat.num_nonneg.trans (Rat.le_iff_sub_nonneg a b).symm

theorem rat_lt : PrimrecRel ((· < ·) : ℚ → ℚ → Prop) :=
  (rat_le.comp snd fst).not.primrecRel.of_eq fun _ _ => not_le

theorem rat_abs : Primrec (fun q : ℚ => |q|) := by
  refine (ite (rat_le.comp (const 0) Primrec.id) Primrec.id rat_neg).of_eq ?_
  intro q
  dsimp
  split
  · next h => exact (abs_of_nonneg h).symm
  · next h => exact (abs_of_neg (not_le.mp h)).symm

end Primrec
end
