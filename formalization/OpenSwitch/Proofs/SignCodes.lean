module

public import OpenSwitch.Proofs.SignSetup

/-!
Compute the data of the varying shear and the bounds used in choosing the sign preset.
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

open Primrec Calc

theorem trio_pr : Primrec trio := by
  have h := Primrec.id (α := ℚ)
  have hm : Primrec middle := by
    apply square_action_pr.comp
    apply mat
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact const _ | exact rat_neg.comp h | exact rat_add.comp (const 1) (rat_mul.comp (const 2) (qsq h))
  have hl : Primrec lastShear := by
    apply square_action_pr.comp
    apply mat; intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact const _ | exact rat_mul.comp (const 2) h |
        exact rat_add.comp (const 1) (rat_mul.comp (const 4) (qsq h))
  exact list_cons.comp (const _) (list_cons.comp hm (one_pr hl))

theorem moving_pr (D : ℚ) : Primrec (moving D) :=
  makeBlock (list_reverse.comp (trio_pr.comp rat_neg)) (const _) (const _)
    (list_cons.comp (const _) (list_reverse.comp trio_pr))

theorem bulk_pr : Primrec bulk :=
  have ⟨hl,hs,ht,hr⟩ := parts (Primrec.id (α := LetterBlock))
  Search.rat_sum_pr.comp ((map_pr (rat_abs.comp (atM Primrec.id 0 0))).comp
    (list_cons.comp hs (list_cons.comp ht (list_append.comp hl hr))))

theorem energyQ_pr : Primrec energyQ :=
  rat_mul.comp (const 2) (qsq rat_natCast)

theorem scaleCap_pr : Primrec₂ scaleCap :=
  Primrec₂.mk (rat_mul.comp (rat_natCast.comp fst) (rat_mul.comp (const 2) (rat_add.comp snd (energyQ_pr.comp fst))))

theorem spacing_pr (N : ℕ) : Primrec₂ (fun H c => spacing H N c) := by
  have h := qsq (fst (α := ℚ) (β := ℚ))
  have h₁ := rat_add.comp (rat_mul.comp (const 2) h) (const 1)
  have ht := rat_mul.comp h₁ (Search.rat_pow_pr h (const N))
  exact Primrec₂.mk (rat_inv.comp (rat_add.comp
    (rat_add.comp (const 2) (rat_div.comp (const 2) (rat_abs.comp snd))) (rat_mul.comp (const 24) ht)))

variable {A : ℕ → Table m 2} {c : ℕ → ℚ}

theorem selected_comp (ha : EffectiveTable A) :
    Computable (fun e => List.ofFn (selectedBlocks (A e))) := by
  have ht : Computable (fun e => List.ofFn (A e)) := by
    refine ((fst.comp (Stream.table_pr 2)).to_comp.comp ha).of_eq fun e => ?_
    simpa using congrArg Prod.fst (Stream.table_read (A e) [])
  exact ((list_transform find_comp).comp ht).of_eq fun e => List.map_ofFn

theorem release_comp (D : ℚ) (ha : EffectiveTable A) (hc : Computable c) :
    Computable (fun e => List.ofFn (releaseBlocks (A e) D (c e))) := by
  refine (Computable.list_concat.comp (selected_comp ha)
    ((moving_pr D).to_comp.comp hc)).of_eq ?_
  intro e
  rw [releaseBlocks,List.ofFn_succ']
  simp

theorem high_comp (D : ℚ) (ha : EffectiveTable A) (hc : Computable c) :
    Computable (fun e => highGain (A e) D (c e)) ∧ Computable (fun e => highCap (A e) D (c e)) := by
  have hm := release_comp D ha (rat_div.to_comp.comp
    (rat_add.to_comp.comp (rat_abs.to_comp.comp hc) (Computable.const 1)) (Computable.const (1-D)))
  have hg := gain_pr.to_comp.comp (Computable.const 0) hm
  have ht := (Search.rat_sum_pr.comp (map_pr bulk_pr)).to_comp.comp hm
  exact ⟨hg,scaleCap_pr.to_comp.comp hg ht⟩

theorem small_comp (D : ℚ) (ha : EffectiveTable A) (hc : Computable c) :
    Computable (fun e => smallStep (A e) D (c e)) :=
  (spacing_pr _).to_comp.comp (high_comp D ha hc).2 hc

theorem setup_comp (D : ℚ) (ha : EffectiveTable A) (hc : Computable c) :
    Computable (fun e => presetCode (signPreset (A e) D (c e))) := by
  have hx := rat_div.to_comp.comp (rat_add.to_comp.comp hc (rat_mul.to_comp.comp
    (Computable.const D) (small_comp D ha hc))) (Computable.const (D-1))
  have hg := (high_comp D ha hc).1
  exact (write_pr.to_comp.comp ((release_comp D ha hx).pair (hg.pair
    (energyQ_pr.to_comp.comp hg)))).of_eq fun e => setup_eq (actualBlocks (A e) D (c e)) _ _

end PolyCircuit
end OpenLoop
end
