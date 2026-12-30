module

public import OpenSwitch.Proofs.RawEdges

/-!
Compute the list of edges and the optional slots before assigning the cyclic vertex indices.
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

def neutral (H : RatMat 3) : RawEdge := (1,1,1,H,false,none)
def rawLetter (i : ℕ) (b : LetterBlock) : List RawEdge :=
  b.before.map neutral ++ [(1,1,1,b.skipOp,false,some (i,b.takeOp))] ++ b.after.map neutral

theorem raw_letter (i : Fin m) (B : LetterBlock) :
    (letterEdges i B).map rawEdge = rawLetter i.val B := by
  simp only [letterEdges,List.map_append,List.map_map]; rfl

theorem neutral_pr : Primrec neutral :=
  (const _).pair ((const _).pair ((const _).pair (Primrec.id.pair (const _))))

theorem rawLetter_pr : Primrec₂ rawLetter := by
  apply Primrec₂.mk
  obtain ⟨hl,hs,ht,hr⟩ := parts (snd (α := ℕ) (β := LetterBlock))
  exact list_append.comp (list_append.comp ((map_pr neutral_pr).comp hl)
    (one_pr ((const _).pair ((const _).pair ((const _).pair
      (hs.pair ((const _).pair (option_some.comp (fst.pair ht)))))))))
    ((map_pr neutral_pr).comp hr)

theorem axis_pr (v : QVec 2) : Primrec fun E => axisBoost E v := by
  apply mat; intro i j
  fin_cases i <;> fin_cases j <;> simp [axisBoost] <;>
    repeat' first | exact Primrec.id | exact const _ | apply rat_add.comp | apply rat_sub.comp |
      apply rat_mul.comp | apply rat_inv.comp

def ampRaw (G : ℕ) (E : ℚ) := (amplificationEdges 0 G E).map rawEdge

theorem raw_amp (m G : ℕ) (E : ℚ) : (amplificationEdges m G E).map rawEdge = ampRaw G E := rfl

theorem ampRaw_pr : Primrec₂ ampRaw := by
  apply Primrec₂.mk
  have hg := rat_natCast.comp (fst (α := ℕ) (β := ℚ))
  have hi := rat_inv.comp hg
  have hf : Primrec fun a : ℕ × ℚ => Matrix.diagonal ![(a.1:ℚ),(a.1:ℚ)⁻¹] := by
    apply mat; intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | exact hg | exact hi | exact const _
  have hb (v : QVec 2) := (axis_pr v).comp (snd (α := ℕ))
  exact list_cons.comp (hg.pair (hi.pair (hf.pair ((hb ![1,0]).pair (const (true,(none : ChoiceData)))))))
    (list_cons.comp (hg.pair (hi.pair ((const _).pair ((hb ![0,1]).pair (const (true,(none : ChoiceData)))))))
      (list_cons.comp ((const _).pair ((const _).pair ((const _).pair ((hb ![0,-1]).pair (const (true,(none : ChoiceData)))))))
        (one_pr ((const _).pair ((const _).pair ((const _).pair ((hb ![-1,0]).pair (const (true,(none : ChoiceData))))))))))

def plainLetters (l : List LetterBlock) :=
  (tab l.length fun i => rawLetter i (l.getD i default)).flatten

theorem plain_pr : Primrec plainLetters :=
  list_flatten.comp (tab_pr (f := fun l i => rawLetter i (l.getD i default)) list_length
    (Primrec₂.mk (rawLetter_pr.comp snd ((list_getD _).comp fst snd))))

theorem plain_eq (b : Fin m → LetterBlock) (G : ℕ) (E : ℚ) :
    plainLetters (List.ofFn b) ++ ampRaw G E = (half b G E).map rawEdge := by
  simp only [half,List.map_append,List.map_flatMap,raw_letter,raw_amp,plainLetters,
    List.length_ofFn,tab_eq,getD_ofFn]
  rw [List.ofFn_eq_map,List.flatMap_def]

def rawSlots (l : List RawEdge) : List SlotData :=
  (List.range l.length).map (fun i => (i,false)) ++
  ((List.range l.length).filter fun i => (l.getD i default).2.2.2.2.2.isSome).map (fun i => (i,true))

theorem range_fin (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i h h'; simp

theorem slots_eq (e : Fin n → EdgeSpec m) :
    rawSlots (List.ofFn fun i => rawEdge (e i)) =
      (tagList e).map (fun v => (v.1.val,v.2)) := by
  simp only [rawSlots,List.length_ofFn,range_fin,List.filter_map,List.map_map,
    Function.comp_def,getD_ofFn,tagList,List.map_append,rawEdge,Option.isSome_map]

theorem filter_pr {α β : Type} [Primcodable α] [Primcodable β] {l : α → List β}
    {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun x => (l x).filter (f x) := by
  refine (list_foldr (h := fun a (v : β × List β) => if f a v.1 then v.1::v.2 else v.2)
    hl (const []) (Primrec₂.mk (Primrec.ite (Primrec.eq.comp (hf.comp fst (fst.comp snd)) (const true))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)))).of_eq ?_
  intro x; induction l x <;> simp_all [List.filter_cons]

theorem rawSlots_pr : Primrec rawSlots := by
  have h := list_range.comp (list_length (α := RawEdge))
  have h₁ := (list_getD (default : RawEdge)).comp (fst (β := ℕ)) snd
  have h₂ := option_isSome.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp h₁)))))
  exact list_append.comp ((map_pr (Primrec.id.pair (const false))).comp h)
    ((map_pr (Primrec.id.pair (const true))).comp
      (filter_pr (f := fun l i => (l.getD i default).2.2.2.2.2.isSome) h h₂.to₂))

end PolyCircuit
end OpenLoop
end
