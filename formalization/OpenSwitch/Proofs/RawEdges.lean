module

public import OpenSwitch.Proofs.FindBlock

/-!
Encode edge, vertex and slot data, including the predecessor index and the time column.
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

abbrev ChoiceData := Option (ℕ × RatMat 3)
abbrev RawEdge := ℚ × ℚ × RatMat 2 × RatMat 3 × Bool × ChoiceData
abbrev VertexData := RawEdge × QVec 2 × QVec 2 × QVec 2
abbrev SlotData := ℕ × Bool

def rawEdge (e : EdgeSpec m) : RawEdge :=
  (e.a,e.μ,e.destFrame,e.firstOp,e.amplifier,e.secondOp.map (fun p => (p.1.val,p.2)))

variable {h : ℕ}
def vertexData (P : Preset m n h) (i : Fin n) : VertexData :=
  (rawEdge (P.edge i),P.p i,P.b i,P.column i)

def slotData (P : Preset m n h) (s : Fin h) : SlotData := ((P.vertex s).val,P.alt s)

def optCode (p : ChoiceData) : Bits :=
  p.casesOn [false] fun t => [true] ++ natCode t.1 ++ rectCode t.2

def outEdge (v : RawEdge) : Bits := ratCode v.1 ++ ratCode v.2.1 ++
  rectCode v.2.2.1 ++ rectCode v.2.2.2.1 ++ [v.2.2.2.2.1] ++ optCode v.2.2.2.2.2

def outNode (v : VertexData) : Bits := outEdge v.1 ++ vectorCode v.2.1 ++
  vectorCode v.2.2.1 ++ vectorCode v.2.2.2

def outSlot (v : SlotData) : Bits := natCode v.1 ++ [v.2]

@[simp] theorem raw_out (e : EdgeSpec m) : outEdge (rawEdge e) = edgeCode e := by
  unfold outEdge rawEdge edgeCode optCode
  dsimp only
  cases e.secondOp <;> rfl

theorem preset_out (P : Preset m n h) : presetCode P =
    natCode m ++ natCode n ++ natCode h ++ natCode P.G ++ ratCode P.E ++
    natCode P.root.val ++ natCode P.pre.val ++ putList blockCode (List.ofFn P.blocks) ++
    putList outNode (List.ofFn (vertexData P)) ++ putList outSlot (List.ofFn (slotData P)) := by
  simp [presetCode,putList,Function.comp_def,outNode,outSlot,vertexData,slotData]

open Primrec Calc
variable {α β : Type} [Primcodable α] [Primcodable β]

theorem one_pr {f : α → β} (h : Primrec f) : Primrec (fun a => [f a]) := list_cons.comp h (const [])

theorem opt_pr : Primrec optCode := by
  refine option_casesOn (g := fun _ (v : ℕ × RatMat 3) => [true] ++ natCode v.1 ++ rectCode v.2)
    Primrec.id (const _) (Primrec₂.mk ?_)
  exact list_append.comp (list_append.comp (const _) (natCode_pr.comp (fst.comp snd)))
    (rect_out.comp (snd.comp snd))

theorem edge_pr : Primrec outEdge := by
  have ht := snd (α := ℚ) (β := ℚ × RatMat 2 × RatMat 3 × Bool × ChoiceData)
  have ha := snd.comp ht
  have hb := snd.comp ha
  have hc := snd.comp hb
  exact list_append.comp (list_append.comp (list_append.comp (list_append.comp
    (list_append.comp (ratCode_pr.comp fst) (ratCode_pr.comp (fst.comp ht)))
    (rect_out.comp (fst.comp ha))) (rect_out.comp (fst.comp hb))) (one_pr (fst.comp hc)))
      (opt_pr.comp (snd.comp hc))

theorem node_pr : Primrec outNode := by
  exact list_append.comp (list_append.comp (list_append.comp (edge_pr.comp fst)
    (vector_out.comp (fst.comp snd))) (vector_out.comp (fst.comp (snd.comp snd))))
    (vector_out.comp (snd.comp (snd.comp snd)))

theorem slot_pr : Primrec outSlot :=
  list_append.comp (natCode_pr.comp fst) (one_pr snd)

theorem point_pr : Primrec₂ pointAt := by
  have hp : Primrec₂ parabola := by
    apply Primrec₂.mk
    apply fn; intro i
    fin_cases i <;> simp [parabola] <;>
      repeat' first | apply rat_sub.comp | apply rat_mul.comp | apply rat_natCast.comp | exact fst | exact snd | exact const _
  apply Primrec₂.mk
  apply Primrec.ite (nat_lt.comp snd fst) (hp.comp fst snd)
  exact fn fun i => rat_neg.comp (atFn (hp.comp fst (nat_sub.comp snd fst)) i)

theorem support_pr : Primrec₂ supportAt := by
  have hp : Primrec₂ upwards := by
    apply Primrec₂.mk
    apply fn; intro i
    fin_cases i <;> simp [upwards] <;>
      repeat' first | apply rat_sub.comp | apply rat_mul.comp | apply rat_natCast.comp | exact fst | exact snd | exact const _
  apply Primrec₂.mk
  apply Primrec.ite (nat_lt.comp snd fst) (hp.comp fst snd)
  exact fn fun i => rat_neg.comp (atFn (hp.comp fst (nat_sub.comp snd fst)) i)

def priorIndex (n t : ℕ) := if t=0 then n-1 else t-1

theorem prior_pr : Primrec₂ priorIndex :=
  (Primrec.ite (Primrec.eq.comp snd (const 0)) (nat_sub.comp fst (const 1))
    (nat_sub.comp snd (const 1))).to₂

def rawColumn (E : ℚ) (v : RawEdge) : QVec 2 :=
  let a := v.2.2.2.1
  if v.2.2.2.2.1 then ((E-E⁻¹)/2)⁻¹ • ![a 0 1,a 0 2]
  else if v.2.2.2.2.2.isSome then ![1,0] else ![a 0 1,a 0 2]

@[simp] theorem rawColumn_eq (e : EdgeSpec m) :
    rawColumn E (rawEdge e) = columnFor E e := by simp [rawColumn,rawEdge,columnFor]

theorem column_pr : Primrec₂ rawColumn := by
  have h := snd (α := ℚ) (β := RawEdge)
  have h₁ := snd.comp (snd.comp (snd.comp h))
  have h₂ := snd.comp h₁
  have hf := fst.comp h₁
  have hv : Primrec fun v : ℚ × RawEdge => ![v.2.2.2.2.1 0 1,v.2.2.2.2.1 0 2] := by
    apply fn; intro i; fin_cases i <;> simp <;> exact atM hf _ _
  apply Primrec₂.mk
  exact Primrec.ite (Primrec.eq.comp (fst.comp h₂) (const true))
    (vscale (rat_inv.comp (rat_div.comp (rat_sub.comp fst (rat_inv.comp fst)) (const 2))) hv)
    (Primrec.ite (Primrec.eq.comp (option_isSome.comp (snd.comp h₂)) (const true))
      (const _) hv)

end PolyCircuit
end OpenLoop
end
