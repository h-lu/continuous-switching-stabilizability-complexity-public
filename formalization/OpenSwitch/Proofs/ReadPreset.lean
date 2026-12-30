module

public import OpenSwitch.Proofs.ChoiceCode

/-!
Decode complete presets and fitting requests, with explicit recovery of each encoded field.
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

open Primrec OpenLoop.Stream

def readBlock : Reader LetterBlock :=
  post (Stream.pair (sized (rect 3 3)) (Stream.pair (rect 3 3) (Stream.pair (rect 3 3)
    (sized (rect 3 3))))) bEquiv.symm

theorem readBlock_pr : Primrec readBlock :=
  have h := rect_pr 3 3
  post_pr (pair_pr (sized_pr h) (pair_pr h (pair_pr h (sized_pr h))))
    (Primrec.of_equiv_symm (e := bEquiv))

theorem readBlock_ok (b : LetterBlock) (s : Bits) :
    readBlock (blockCode b ++ s) = (b,s) := by
  have h (l : List (RatMat 3)) (s) :
      sized (rect 3 3) (natCode l.length ++ ((l.map rectCode).flatten ++ s)) = (l,s) :=
    sized_out (c := rectCode) (r := rect 3 3) rect_read l s
  simp only [readBlock,blockCode,post,Stream.pair,List.append_assoc,h,rect_read]
  rfl

def readChoice : Reader ChoiceData := fun w =>
  if w.headI then post (Stream.pair readNat (rect 3 3)) some w.tail else (none,w.tail)

theorem readChoice_pr : Primrec readChoice :=
  Primrec.ite (Primrec.eq.comp list_headI (const true))
    ((post_pr (pair_pr readNat_pr (rect_pr 3 3)) option_some).comp list_tail)
    ((const _).pair list_tail)

theorem readChoice_ok (p : ChoiceData) (s : Bits) : readChoice (optCode p ++ s) = (p,s) := by
  cases p with
  | none => rfl
  | some p =>
    change post (Stream.pair readNat (rect 3 3)) some ((natCode p.1 ++ rectCode p.2) ++ s) = _
    simp [post,Stream.pair,List.append_assoc]

def readEdge : Reader RawEdge :=
  Stream.pair readRat (Stream.pair readRat (Stream.pair (rect 2 2) (Stream.pair (rect 3 3)
    (Stream.pair bit readChoice))))

theorem readEdge_pr : Primrec readEdge :=
  pair_pr readRat_pr (pair_pr readRat_pr (pair_pr (rect_pr 2 2)
    (pair_pr (rect_pr 3 3) (pair_pr bit_pr readChoice_pr))))

theorem readEdge_ok (v : RawEdge) (s : Bits) : readEdge (outEdge v ++ s) = (v,s) := by
  simp only [readEdge,outEdge,Stream.pair,List.append_assoc,readRat_code,rect_read,bit_out,readChoice_ok]

def readNode : Reader VertexData :=
  Stream.pair readEdge (Stream.pair (vector 2) (Stream.pair (vector 2) (vector 2)))

theorem readNode_pr : Primrec readNode :=
  pair_pr readEdge_pr (pair_pr (vector_pr _) (pair_pr (vector_pr _) (vector_pr _)))

theorem readNode_ok (v : VertexData) (s : Bits) : readNode (outNode v ++ s) = (v,s) := by
  simp only [readNode,outNode,Stream.pair,List.append_assoc,readEdge_ok,vector_read]

def readSlot : Reader SlotData := Stream.pair readNat bit

theorem readSlot_pr : Primrec readSlot := pair_pr readNat_pr bit_pr

theorem readSlot_ok (v : SlotData) (s : Bits) : readSlot (outSlot v ++ s) = (v,s) := by
  simp only [readSlot,outSlot,Stream.pair,List.append_assoc,readNat_code,bit_out]

structure Request where
  m : ℕ
  n : ℕ
  h : ℕ
  data : Preset m n h
  L : ℚ

abbrev Packed := ℕ × ℕ × ℕ × ℚ × ℕ × ℕ × ℚ × List VertexData × List SlotData

def Request.fields (x : Request) : Packed :=
  (x.n,x.h,x.data.G,x.data.E,x.data.root.val,x.data.pre.val,x.L,
    List.ofFn (vertexData x.data),List.ofFn (slotData x.data))

def parsePayload (x : Bits) : Packed :=
  let m := readNat x
  let n := readNat m.2
  let h := readNat n.2
  let G := readNat h.2
  let E := readRat G.2
  let i := readNat E.2
  let j := readNat i.2
  let b := readMany readBlock m.1 j.2
  let v := readMany readNode n.1 b.2
  let s := readMany readSlot h.1 v.2
  (n.1,h.1,G.1,E.1,i.1,j.1,(readRat s.2).1,v.1,s.1)

theorem payload_pr : Primrec parsePayload := by
  have hm := readNat_pr
  have hn := readNat_pr.comp (snd.comp hm)
  have hh := readNat_pr.comp (snd.comp hn)
  have hg := readNat_pr.comp (snd.comp hh)
  have he := readRat_pr.comp (snd.comp hg)
  have hi := readNat_pr.comp (snd.comp he)
  have hj := readNat_pr.comp (snd.comp hi)
  have hb := (many_pr readBlock_pr).comp (fst.comp hm) (snd.comp hj)
  have hv := (many_pr readNode_pr).comp (fst.comp hn) (snd.comp hb)
  have hs := (many_pr readSlot_pr).comp (fst.comp hh) (snd.comp hv)
  have hl := fst.comp (readRat_pr.comp (snd.comp hs))
  exact (fst.comp hn).pair ((fst.comp hh).pair ((fst.comp hg).pair ((fst.comp he).pair
    ((fst.comp hi).pair ((fst.comp hj).pair (hl.pair ((fst.comp hv).pair (fst.comp hs))))))))

theorem read_payload (x : Request) :
    parsePayload (presetCode x.data ++ ratCode x.L) = x.fields := by
  have hb := many_out (c := blockCode) readBlock_ok (List.ofFn x.data.blocks)
  have hv := many_out (c := outNode) readNode_ok (List.ofFn (vertexData x.data))
  have hs := many_out (c := outSlot) readSlot_ok (List.ofFn (slotData x.data))
  simp only [List.length_ofFn] at hb hv hs
  simp only [parsePayload,preset_out,List.append_assoc,readNat_code,readRat_code,hb,hv,hs,
    readRat_alone,Request.fields]

end PolyCircuit
end OpenLoop
end
