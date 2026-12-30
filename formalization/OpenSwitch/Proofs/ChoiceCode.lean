module

public import OpenSwitch.Proofs.PickPreset
public import OpenSwitch.Proofs.Stream

/-!
Encode the selection of blocks and the resulting preset as a total computation on bit strings.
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

theorem list_transform {α β : Type} [Primcodable α] [Primcodable β] [Inhabited α]
    {f : α → β} (h : Computable f) : Computable (List.map f) := by
  have hc : Coded (id : List α → List α) (fun l => List.ofFn fun i => f (l.get i)) := by
    apply Coded.over_range ((Coded.self _).pr list_length)
    let u := fun z : (Σ l : List α, Fin l.length) => (z.1,z.2.val)
    exact (((Coded.self u).fst.pr₂ (Coded.self u).snd (list_getD default)).comp h).eq
      fun z => by rw [List.getD_eq_getElem _ _ z.2.isLt]; rfl
  obtain ⟨g,hg,he⟩ := hc
  exact hg.of_eq fun l => by
    have hh := he l
    rw [id_eq] at hh
    exact hh.trans (List.map_ofFn.symm.trans (congrArg _ (List.ofFn_get _)))

def fromBlocks (l : List LetterBlock) (K : ℕ) :=
  let G := K + 2 + ⌈2 / (l.map fee).prod^2⌉₊
  writeSetup l G ((G:ℚ)^2+1)

theorem blocks_pr : Primrec₂ fromBlocks := by
  have hg := gain_pr.comp (snd (α := List LetterBlock)) fst
  exact (write_pr.comp (fst.pair (hg.pair (rat_add.comp (qsq (rat_natCast.comp hg)) (const 1))))).to₂

def chooseProgram (x : Bits) : Bits :=
  let v := Stream.table 2 x
  let w := readRat v.2
  fromBlocks (v.1.map findBlock) (readNat w.2).1

theorem choose_comp : Computable chooseProgram :=
  have ht := Stream.table_pr 2
  blocks_pr.to_comp.comp ((list_transform find_comp).comp (fst.comp ht).to_comp)
    (fst.comp (readNat_pr.comp (snd.comp (readRat_pr.comp (snd.comp ht))))).to_comp

theorem choose_ok (A : Table m 2) (D : ℚ) (K : ℕ) :
    chooseProgram (encode A ++ ratCode D ++ natCode K) = presetCode (makePreset A K) := by
  have hn := readNat_code K []
  rw [List.append_nil] at hn
  simp only [chooseProgram,List.append_assoc,Stream.table_read,readRat_code,hn,List.map_ofFn]
  exact setup_eq (selectedBlocks A) _ _

theorem chosen_bound (A : Table m 2) (hd : 0 < D) (he : D < 1)
    (hs : ∀ i, PlanarSpectrum (A i) D) (K : ℕ) :
    let l := half (selectedBlocks A) (chosenGain A K) (chosenE A K)
    (tagList (rebuilt l)).length ≤ 2*(2*(22*m+4)) := by
  exact (tag_length _).2.trans (Nat.mul_le_mul_left _ (by
    rw [List.length_append]
    have := half_short (b := selectedBlocks A) (fun i => (find_ok hd he (hs i)).2)
      (chosenGain A K) (chosenE A K)
    omega))

end PolyCircuit
end OpenLoop
end
