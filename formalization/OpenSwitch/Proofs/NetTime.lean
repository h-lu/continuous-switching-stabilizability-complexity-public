module

public import OpenSwitch.Proofs.NetSize
public import OpenSwitch.Proofs.NetWitness

/-!
Build a system of quadratic equations in polynomial time directly from the encoded formula.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace StrictReal
open Timed


variable {ι : Type} {c : ι → Bits} {x y : ι → ExprR} {f g : ι → FormR}

theorem timedName (h : Works c x) : Works c (fun i => name (x i)) :=
  (Works.const 0).pair h.term
theorem timedBit (h : Works c f) : Works c (fun i => bitVar (f i)) :=
  (Works.const 1).pair h.formula
theorem timedAux (h : Works c f) (k : ℕ) : Works c (fun i => aux k (f i)) :=
  (Works.const k).pair h.formula

theorem ruleTree : Memo.TermRules tree := by
  refine ⟨treeSized, ?_, ?_, ?_, ?_⟩
  · intro κ d z hz
    have hv := timedName hz.atomZ
    have ht := hz.zneg
    simp only [tree,integerGate]
    exact ((((Works.const (1 : ℤ)).pair (hv.singleton)).cons ((ht.pair (Works.const [])).singleton)).singleton)
  · intro κ d z hz; simp only [tree]; exact Works.const []
  · intro κ d a b ha hb
    have hx := timedName ha.1
    have hy := timedName hb.1
    have hv := timedName (ha.1.plus hb.1)
    simp only [tree,addGate]
    refine (ha.2.append hb.2).append ?_
    exact ((((Works.const (1 : ℤ)).pair (hv.singleton)).cons (((Works.const (-1 : ℤ)).pair (hx.singleton)).cons (((Works.const (-1 : ℤ)).pair (hy.singleton)).singleton))).singleton)
  · intro κ d a b ha hb
    have hx := timedName ha.1
    have hy := timedName hb.1
    have hv := timedName (ha.1.times hb.1)
    simp only [tree,mulGate]
    refine (ha.2.append hb.2).append ?_
    exact ((((Works.const (1 : ℤ)).pair (hv.singleton)).cons (((Works.const (-1 : ℤ)).pair (hx.cons (hy.singleton))).singleton)).singleton)

theorem ruleLogic : Memo.FormRules tree logic := by
  refine ⟨ruleTree,logicSized, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ d a b ha hb
    have hx := timedName ha.1
    have hy := timedName hb.1
    have hv := timedBit (ha.1.equal hb.1)
    have ht := timedAux (ha.1.equal hb.1) 2
    simp only [logic,eqGate]
    refine (ha.2.append hb.2).append ?_
    exact ((((Works.const (1 : ℤ)).pair (hx.cons (hv.singleton))).cons (((Works.const (-1 : ℤ)).pair (hy.cons (hv.singleton))).singleton)).cons ((((Works.const (1 : ℤ)).pair (hx.cons (ht.singleton))).cons (((Works.const (-1 : ℤ)).pair (hy.cons (ht.singleton))).cons (((Works.const (1 : ℤ)).pair (hv.singleton)).cons (((Works.const (-1 : ℤ)).pair (Works.const [])).singleton)))).singleton))
  · intro κ d a b ha hb
    have hx := timedName ha.1
    have hy := timedName hb.1
    have hv := timedBit (ha.1.less hb.1)
    have ht := timedAux (ha.1.less hb.1) 2
    have hu := timedAux (ha.1.less hb.1) 3
    have hw := timedAux (ha.1.less hb.1) 4
    simp only [logic,ltGate]
    refine (ha.2.append hb.2).append ?_
    exact ((((Works.const (1 : ℤ)).pair (hy.singleton)).cons (((Works.const (-1 : ℤ)).pair (hx.singleton)).cons (((Works.const (-1 : ℤ)).pair (hu.cons (hu.singleton))).cons (((Works.const (1 : ℤ)).pair (hw.cons (hw.singleton))).singleton)))).cons ((((Works.const (1 : ℤ)).pair (hu.cons (hw.singleton))).singleton).cons ((((Works.const (1 : ℤ)).pair (hu.singleton)).cons (((Works.const (-1 : ℤ)).pair (hu.cons (hv.singleton))).singleton)).cons ((((Works.const (1 : ℤ)).pair (hu.cons (ht.singleton))).cons (((Works.const (-1 : ℤ)).pair (hv.singleton)).singleton)).singleton))))
  · intro κ d a ha
    have hx := timedBit ha.1
    have hv := timedBit ha.1.deny
    simp only [logic,negGate]
    refine ha.2.append ?_
    exact ((((Works.const (1 : ℤ)).pair (hv.singleton)).cons (((Works.const (1 : ℤ)).pair (hx.singleton)).cons (((Works.const (-1 : ℤ)).pair (Works.const [])).singleton))).singleton)
  · intro κ d a b ha hb
    have hx := timedBit ha.1
    have hy := timedBit hb.1
    have hv := timedBit (ha.1.both hb.1)
    simp only [logic,andGate]
    refine (ha.2.append hb.2).append ?_
    exact ((((Works.const (1 : ℤ)).pair (hv.singleton)).cons (((Works.const (-1 : ℤ)).pair (hx.cons (hy.singleton))).singleton)).singleton)
  · intro κ d a b ha hb
    have hx := timedBit ha.1
    have hy := timedBit hb.1
    have hv := timedBit (ha.1.either hb.1)
    simp only [logic,orGate]
    refine (ha.2.append hb.2).append ?_
    exact ((((Works.const (1 : ℤ)).pair (hv.singleton)).cons (((Works.const (-1 : ℤ)).pair (hx.singleton)).cons (((Works.const (-1 : ℤ)).pair (hy.singleton)).cons (((Works.const (1 : ℤ)).pair (hx.cons (hy.singleton))).singleton)))).singleton)

def system (w : Bits) :=
  let f := (Memo.decode Memo.zeroF w).1
  if formulaCode f = w then assertForm f else [[(1,[])]]

theorem system_correct (w : Bits) : (∃ x, Meets (system w) x) ↔ ETR w := by
  by_cases h : Sentence w
  · obtain ⟨f,rfl⟩ := h
    simp only [system,decF,ite_true,net_correct,etr_code]
  · have he : formulaCode (Memo.decode Memo.zeroF w).1 ≠ w := fun e => h ⟨_,e.symm⟩
    have hj : ¬ ETR w := fun ⟨f,e,_⟩ => h ⟨f,e⟩
    simp [system,he,hj,val,term]

theorem quadraticSystem (w : Bits) : Quadratic (system w) := by
  simp only [system]
  split
  · apply quadraticAssert
  · simp [Quadratic,Low]

theorem timedSystem : Works write system := by
  have h := Works.self Bits
  have hs := (ruleLogic.parse h).first
  have hv := timedBit hs.1
  unfold system assertForm
  refine (hs.1.formula.sameBits h).ite (hs.2.append ?_) (Works.const _)
  simp only [integerGate]
  exact ((((Works.const (1 : ℤ)).pair (hv.singleton)).cons (((Works.const (-1 : ℤ)).pair (Works.const [])).singleton)).singleton)

end StrictReal
end OpenLoop
end
