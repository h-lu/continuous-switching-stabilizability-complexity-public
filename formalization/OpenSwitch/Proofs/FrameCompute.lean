module

public import OpenSwitch.Proofs.ReadPreset
public import OpenSwitch.Proofs.AllPaths

/-!
Primitive recursive operations for frame data, corrected readouts and the numerical costs of
jumps.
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

theorem pair_pr : Primrec₂ (@pairQ d) :=
  Primrec₂.mk (sum _ fun i _ => rat_mul.comp (atFn fst i) (atFn snd i))

theorem proj_pr : Primrec projRow :=
  vscale (rat_inv.comp (pair_pr.comp Primrec.id Primrec.id)) Primrec.id

theorem along_pr : Primrec₂ along := by
  apply Primrec₂.mk
  apply fn; intro i
  fin_cases i <;> simp [along] <;>
    repeat' first | exact const _ | exact fst | exact atM snd _ _ | apply rat_mul.comp | apply rat_sub.comp

theorem inward_pr : Primrec fun t : ℚ × ℚ × RatMat 3 × QVec 2 =>
    inward t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  have h := snd (α := ℚ) (β := ℚ × RatMat 3 × QVec 2)
  have hu := fst.comp h
  have hh := fst.comp (snd.comp h)
  have hr := snd.comp (snd.comp h)
  have ha := fst (α := ℚ) (β := ℚ × RatMat 3 × QVec 2)
  have hg := rat_add.comp (qsq (atFn hr 0)) (qsq (atFn hr 1))
  have hx := rat_sub.comp (rat_mul.comp ha (atM hh 0 0)) hu
  apply fn; intro i
  fin_cases i
  · exact rat_div.comp (rat_mul.comp ha (rat_add.comp
      (rat_mul.comp (atM hh 0 1) (atFn hr 0)) (rat_mul.comp (atM hh 0 2) (atFn hr 1)))) hg
  · exact rat_div.comp (rat_mul.comp hx (atFn hr 0)) hg
  · exact rat_div.comp (rat_mul.comp hx (atFn hr 1)) hg

theorem out_pr : Primrec₂ (@rectOuter n d) :=
  Primrec₂.mk (mat fun i j => rat_mul.comp (atFn fst i) (atFn snd j))

theorem vsub_pr : Primrec₂ fun v w : QVec d => v-w :=
  Primrec₂.mk (fn fun i => rat_sub.comp (atFn fst i) (atFn snd i))

theorem msub_pr : Primrec₂ fun v w : RatMat d => v-w :=
  Primrec₂.mk (mat fun i j => rat_sub.comp (atM fst i j) (atM snd i j))

theorem correct_pr : Primrec fun t : ℚ × QVec 2 × QVec 2 × QVec 3 × QVec 3 =>
    correct t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  have ht := snd (α := ℚ) (β := QVec 2 × QVec 2 × QVec 3 × QVec 3)
  have hu := snd.comp ht
  have hv := snd.comp hu
  have hp := out_pr.comp (fst.comp hv) (proj_pr.comp (fst.comp ht))
  have hq := scale (rat_inv.comp fst) (out_pr.comp (snd.comp hv) (proj_pr.comp (fst.comp hu)))
  exact mat fun i j => rat_add.comp (atM hp i j) (atM hq i j)

def rawBoost (e : RawEdge) (b : Bool) : RatMat 3 :=
  if b then (e.2.2.2.2.2.map Prod.snd).getD e.2.2.2.1 else e.2.2.2.1

theorem rawBoost_pr : Primrec₂ rawBoost := by
  have h := fst (α := RawEdge) (β := Bool)
  have ht := snd.comp (snd.comp (snd.comp h))
  have hf := fst.comp ht
  have hs := snd.comp (snd.comp ht)
  exact (Primrec.ite (Primrec.eq.comp snd (const true))
    (option_getD.comp (option_map (g := fun _ => Prod.snd) hs (Primrec₂.mk (snd.comp snd))) hf)
    hf).to₂

theorem rawBoost_eq (e : EdgeSpec m) (b : Bool) :
    rawBoost (rawEdge e) b = chosen e b := by simp [rawBoost,rawEdge,chosen,Function.comp_def]

theorem store_pr : Primrec fun a : QVec 2 × RatMat 2 × RatMat 2 =>
    store a.1 a.2.1 a.2.2 := by
  have hp := fst (α := QVec 2) (β := RatMat 2 × RatMat 2)
  have hf := fst.comp (snd (α := QVec 2) (β := RatMat 2 × RatMat 2))
  have hw := mm (snd.comp snd) hf
  apply mat; intro i j
  fin_cases i <;> fin_cases j <;> simp [store] <;>
    first | exact const _ | exact atFn hp _ | exact atM hf _ _ | exact atM hw _ _

theorem read_pr : Primrec fun a : QVec 2 × RatMat 2 × RatMat 2 × Readout =>
    read a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hp := fst (α := QVec 2) (β := RatMat 2 × RatMat 2 × Readout)
  have h := snd (α := QVec 2) (β := RatMat 2 × RatMat 2 × Readout)
  have hf := fst.comp h
  have ht := snd.comp (snd.comp h)
  have hw := mv ht hp
  have hz := mm ht (fst.comp (snd.comp h))
  apply mat; intro i j
  fin_cases i <;> fin_cases j <;> simp [read] <;>
    repeat' first | exact const _ | exact atFn hw _ | exact atM ht _ _ | exact atM hf _ _ |
      exact atM hz _ _ | apply rat_sub.comp | apply rat_neg.comp

theorem margin_pr : Primrec margin := by
  have hv := Primrec.id (α := QVec 3)
  exact rat_div.comp
    (rat_sub.comp (rat_sub.comp (qsq (atFn hv 0)) (qsq (atFn hv 1))) (qsq (atFn hv 2)))
    (rat_mul.comp (const 2) (atFn hv 0))

theorem size_pr : Primrec (@Search.sizeQ d) :=
  sum _ fun i _ => sum _ fun j _ => rat_abs.comp (atM Primrec.id i j)

theorem cost_pr : Primrec fun a : RatMat 3 × RatMat 3 × QVec 3 × ℚ =>
    cost a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have ht := snd (α := RatMat 3) (β := RatMat 3 × QVec 3 × ℚ)
  exact rat_abs.comp (rat_div.comp (rat_add.comp
    (rat_add.comp (snd.comp (snd.comp ht)) (size_pr.comp fst)) (size_pr.comp (fst.comp ht)))
    (margin_pr.comp (fst.comp (snd.comp ht))))

end PolyCircuit
end OpenLoop
end
