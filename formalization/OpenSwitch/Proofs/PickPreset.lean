module

public import OpenSwitch.Proofs.RawSchedule
public import OpenSwitch.Proofs.PolygonColumns

/-!
Compute the vertices, cyclic ordering, gain and readout slots of the chosen preset.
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

def cyclicEdges (l : List RawEdge) :=
  tab l.length fun i => l.getD (priorIndex l.length i) default

theorem cyclic_pr : Primrec cyclicEdges :=
  tab_pr (f := fun (l : List RawEdge) i => l.getD (priorIndex l.length i) default) list_length
    (Primrec₂.mk ((list_getD _).comp fst (prior_pr.comp (list_length.comp fst) snd)))

theorem cyclic_eq (l : List (EdgeSpec m)) :
    cyclicEdges ((l++l).map rawEdge) = List.ofFn fun i => rawEdge (rebuilt l i) := by
  rw [cyclicEdges,List.length_map,tab_eq]
  congr 1
  ext i : 1
  have he : (priorIndex (l++l).length i.val) < ((l++l).map rawEdge).length := by
    rw [List.length_map]; exact (prev i).isLt
  rw [List.getD_eq_getElem _ _ he,List.getElem_map]; rfl

def rawNodes (E : ℚ) (l : List RawEdge) : List VertexData :=
  tab l.length fun i =>
    let e := l.getD i default
    (e,pointAt (l.length/2) i,supportAt (l.length/2) (priorIndex l.length i),rawColumn E e)

theorem rawNodes_pr : Primrec₂ rawNodes := by
  apply Primrec₂.mk
  unfold rawNodes
  apply tab_pr
  · exact list_length.comp snd
  apply Primrec₂.mk
  have hl := snd.comp (fst (α := ℚ × List RawEdge) (β := ℕ))
  have hn := list_length.comp hl
  have hh := nat_div.comp hn (const 2)
  have he := (list_getD default).comp hl snd
  exact he.pair ((point_pr.comp hh snd).pair ((support_pr.comp hh (prior_pr.comp hn snd)).pair
    (column_pr.comp (fst.comp fst) he)))

theorem nodes_eq (b : Fin m → LetterBlock) (G : ℕ) (E : ℚ) :
    rawNodes E (List.ofFn fun i => rawEdge (rebuilt (half b G E) i)) =
      List.ofFn (vertexData (setup b G E)) := by
  simp only [rawNodes,List.length_ofFn,tab_eq,getD_ofFn,rawColumn_eq]; rfl

theorem slot_setup (b : Fin m → LetterBlock) (G : ℕ) (E : ℚ) :
    rawSlots (List.ofFn fun i => rawEdge (rebuilt (half b G E) i)) =
      List.ofFn (slotData (setup b G E)) := by
  rw [slots_eq]
  let e := rebuilt (half b G E)
  change _ = List.ofFn (fun i => (((tagList (rebuilt (half b G E))).get i).1.val,
    ((tagList (rebuilt (half b G E))).get i).2))
  exact (List.map_ofFn (f := (tagList e).get) (g := fun v => (v.1.val,v.2)) |>.symm.trans
    (congrArg _ (List.ofFn_get _))).symm

def writeSetup (l : List LetterBlock) (G : ℕ) (E : ℚ) : Bits :=
  let x := plainLetters l ++ ampRaw G E
  let y := cyclicEdges (x++x)
  let z := rawSlots y
  natCode l.length ++ natCode y.length ++ natCode z.length ++
    natCode G ++ ratCode E ++ natCode 0 ++ natCode (y.length-1) ++ putList blockCode l ++
    putList outNode (rawNodes E y) ++ putList outSlot z

theorem setup_eq (b : Fin m → LetterBlock) (G : ℕ) (E : ℚ) :
    writeSetup (List.ofFn b) G E = presetCode (setup b G E) := by
  rw [writeSetup,plain_eq,← List.map_append,cyclic_eq]
  rw [nodes_eq,slot_setup,preset_out]
  simp only [List.length_ofFn]
  rfl

theorem write_pr : Primrec fun a : List LetterBlock × ℕ × ℚ => writeSetup a.1 a.2.1 a.2.2 := by
  have hl := fst (α := List LetterBlock) (β := ℕ × ℚ)
  have hg := fst.comp (snd (α := List LetterBlock) (β := ℕ × ℚ))
  have he := snd.comp (snd (α := List LetterBlock) (β := ℕ × ℚ))
  have hx := list_append.comp (plain_pr.comp hl) (ampRaw_pr.comp hg he)
  have hy := cyclic_pr.comp (list_append.comp hx hx)
  have hz := rawSlots_pr.comp hy
  have hn := list_length.comp hy
  have h₁ := list_append.comp (natCode_pr.comp (list_length.comp hl)) (natCode_pr.comp hn)
  have h₂ := list_append.comp (list_append.comp h₁ (natCode_pr.comp (list_length.comp hz))) (natCode_pr.comp hg)
  have h₃ := list_append.comp (list_append.comp h₂ (ratCode_pr.comp he)) (const (natCode 0))
  have h₄ := list_append.comp h₃ (natCode_pr.comp (nat_sub.comp hn (const 1)))
  exact list_append.comp (list_append.comp (list_append.comp h₄ ((putList_pr block_out).comp hl))
    ((putList_pr node_pr).comp (rawNodes_pr.comp he hy))) ((putList_pr slot_pr).comp hz)

def selectedBlocks (A : Table m 2) := fun i => findBlock (A i)
def chosenGain (A : Table m 2) (K : ℕ) := gainSize K (selectedBlocks A)
def chosenE (A : Table m 2) (K : ℕ) := (chosenGain A K:ℚ)^2+1
def makePreset (A : Table m 2) (K : ℕ) := setup (selectedBlocks A) (chosenGain A K) (chosenE A K)

theorem chosen_spec (A : Table m 2) (hd : 0 < D) (he : D < 1)
    (hs : ∀ i, PlanarSpectrum (A i) D) (K : ℕ) :
    let P := makePreset A K
    K ≤ P.G ∧ FixedData A P ∧ Doubles A P.G := by
  have hb (i : Fin m) : BlockFor (A i) (selectedBlocks A i) := (find_ok hd he (hs i)).1
  obtain ⟨hk,hg,ht⟩ := enough _ hb K
  exact ⟨hk,setup_fixed hg (by unfold chosenE chosenGain; linarith) hb,ht⟩

end PolyCircuit
end OpenLoop
end
