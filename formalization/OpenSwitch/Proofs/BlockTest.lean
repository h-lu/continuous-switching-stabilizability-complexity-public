module

public import OpenSwitch.Proofs.PrimMatrices
public import OpenSwitch.Proofs.Optional

/-!
Decide the rational identities and positivity conditions for a candidate optional block.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace PolyCircuit
variable {D E : ℚ} {M N : RatMat 2} {X Y : Vec 3}

abbrev BFields := List (RatMat 3) × RatMat 3 × RatMat 3 × List (RatMat 3)

def bEquiv : LetterBlock ≃ BFields :=
  ⟨fun B => (B.before,B.skipOp,B.takeOp,B.after),fun v => ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩,
    fun _ => rfl,fun _ => rfl⟩

scoped instance bPrim : Primcodable LetterBlock := Primcodable.ofEquiv _ bEquiv
scoped instance bInit : Inhabited LetterBlock := ⟨⟨[],1,1,[]⟩⟩

open Primrec Calc
variable {α : Type} [Primcodable α] {V : α → LetterBlock}

theorem parts (h : Primrec V) : Primrec (fun a => (V a).before) ∧
    Primrec (fun a => (V a).skipOp) ∧ Primrec (fun a => (V a).takeOp) ∧
    Primrec (fun a => (V a).after) :=
  have hh := (Primrec.of_equiv_iff bEquiv).mpr h
  ⟨fst.comp hh,fst.comp (snd.comp hh),fst.comp (snd.comp (snd.comp hh)),snd.comp (snd.comp (snd.comp hh))⟩

theorem makeBlock {l r : α → List (RatMat 3)} {s t : α → RatMat 3}
    (hl : Primrec l) (hs : Primrec s) (ht : Primrec t) (hr : Primrec r) :
    Primrec fun a => (⟨l a,s a,t a,r a⟩ : LetterBlock) :=
  (Primrec.of_equiv_iff bEquiv).mp (hl.pair (hs.pair (ht.pair hr)))

theorem boostForm_pr {c a b : α → ℚ} (hc : Primrec c) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => boostForm (c x) (a x) (b x) := by
  have hh := rat_add.comp hc (const 1)
  have h₁ := rat_add.comp (const 1) (rat_div.comp (qsq ha) hh)
  have h₂ := rat_div.comp (rat_mul.comp ha hb) hh
  have h₃ := rat_add.comp (const 1) (rat_div.comp (qsq hb) hh)
  apply mat; intro i j
  fin_cases i <;> fin_cases j <;> first | exact hc | exact ha | exact hb | exact h₁ | exact h₂ | exact h₃

theorem boost_pr : PrimrecPred IsBoost := by
  have h (i j : Fin 3) := atM (Primrec.id (α := RatMat 3)) i j
  refine ((rat_lt.comp (const 1) (h 0 0)).and
    ((Primrec.eq.comp (rat_add.comp (qsq (h 0 1)) (qsq (h 0 2))) (rat_sub.comp (qsq (h 0 0)) (const 1))).and
    (Primrec.eq.comp Primrec.id (boostForm_pr (h 0 0) (h 0 1) (h 0 2))))).of_eq ?_
  intro B
  simp only [id_eq]
  refine ⟨fun ⟨hc,he,hh⟩ => ?_,form_of_boost⟩
  exact hh.symm ▸ isBoost_of_form hc he

def PositiveAxis (H : RatMat 3) := ∃ a : ℝ, 0 < a ∧ realMat H = boost ![1,0] a

theorem positive_pr : PrimrecPred PositiveAxis := by
  have h (i j : Fin 3) := atM (Primrec.id (α := RatMat 3)) i j
  refine (boost_pr.and ((rat_lt.comp (const 0) (h 0 1)).and
    (Primrec.eq.comp (h 0 2) (const 0)))).of_eq ?_
  intro B
  simp only [id_eq]
  constructor
  · rintro ⟨⟨v,θ,hv,ht,he⟩,hp,hq⟩
    have h₁ : (B 0 1:ℝ) = Real.sinh θ*v 0 := congrFun (congrFun he 0) 1
    have h₂ : (B 0 2:ℝ) = Real.sinh θ*v 1 := congrFun (congrFun he 0) 2
    have hs := Real.sinh_pos_iff.mpr ht
    rw [hq,Rat.cast_zero] at h₂
    have hzero := (mul_eq_zero.mp h₂.symm).resolve_left hs.ne'
    have hv₀ := pos_of_mul_pos_right (h₁ ▸ (Rat.cast_pos (K := ℝ)).mpr hp : 0 < Real.sinh θ*v 0) hs.le
    have hv₁ := unit_sq hv
    rw [hzero] at hv₁
    have hv' : v = ![1,0] := by
      ext i; fin_cases i
      · change v 0 = 1; nlinarith
      · exact hzero
    exact ⟨θ,ht,by rw [he,hv']⟩
  · rintro ⟨θ,ht,he⟩
    have h₁ : (B 0 1:ℝ) = Real.sinh θ*1 := congrFun (congrFun he 0) 1
    have h₂ : (B 0 2:ℝ) = Real.sinh θ*0 := congrFun (congrFun he 0) 2
    exact ⟨⟨_,_,by simp [length₂,Fin.sum_univ_two],ht,he⟩,
      (Rat.cast_pos (K := ℝ)).mp (by rw [h₁,mul_one]; exact Real.sinh_pos_iff.mpr ht),
      Rat.cast_injective (α := ℝ) (by rw [h₂,Rat.cast_zero,mul_zero])⟩

theorem square_action_pr : Primrec actQ := by
  have h := Primrec.id (α := RatMat 2)
  apply scale (rat_inv.comp (det h))
  apply mat; intro i j
  fin_cases i <;> fin_cases j <;> simp [quad] <;>
    repeat' first | apply rat_add.comp | apply rat_mul.comp |
      apply rat_sub.comp | apply qsq | exact atM h _ _ | exact const _

theorem block_pr : PrimrecRel BlockFor := by
  obtain ⟨hl,hs,ht,hr⟩ := parts (snd (α := RatMat 2) (β := LetterBlock))
  have hp := matlist_prod.comp (list_reverse.comp hr)
  have hq := matlist_prod.comp (list_reverse.comp hl)
  refine ((boost_pr.forall_mem_list.comp (list_append.comp hl hr)).and
    (((positive_pr.comp hs).and (positive_pr.comp ht)).and
      ((Primrec.eq.comp (mm (mm hp hs) hq) (const 1)).and
        (Primrec.eq.comp (mm (mm hp ht) hq) (square_action_pr.comp fst))))).of_eq ?_
  intro a
  rw [BlockFor,actQ_eq_iff]
  simp only [PositiveAxis]
  constructor
  · rintro ⟨h,⟨⟨u,hu,he⟩,⟨v,hv,hf⟩⟩,hz,hq⟩
    exact ⟨h,⟨u,v,hu,hv,he,hf⟩,hz,hq⟩
  · rintro ⟨h,⟨u,v,hu,hv,he,hf⟩,hz,hq⟩
    exact ⟨h,⟨⟨u,hu,he⟩,⟨v,hv,hf⟩⟩,hz,hq⟩

end PolyCircuit
end OpenLoop
end
