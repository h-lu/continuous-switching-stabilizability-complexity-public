module

public import OpenSwitch.Proofs.BlockTest
public import OpenSwitch.Proofs.Blueprint

/-!
Search for a rational optional block, proving termination also on inputs outside the spectral
class.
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
def ValidLetter (M : RatMat 2) := 0 < M.det ∧ M.det < 1 ∧ M.trace = 1+M.det

theorem valid_pr : PrimrecPred ValidLetter := by
  have h := Primrec.id (α := RatMat 2)
  have hh := det h
  have ht : Primrec (fun M : RatMat 2 => M.trace) := by
    simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]
    exact rat_add.comp (atM h _ _) (atM h _ _)
  exact (rat_lt.comp (const 0) hh).and ((rat_lt.comp hh (const 1)).and
    (Primrec.eq.comp ht (rat_add.comp (const 1) hh)))

def candidate (n : ℕ) : LetterBlock := (Encodable.decode n).getD default

theorem candidate_pr : Primrec candidate := option_getD.comp Primrec.decode (const _)

def testBlock (M : RatMat 2) (n : ℕ) :=
  ¬ ValidLetter M ∨ (BlockFor M (candidate n) ∧ blockSize (candidate n) ≤ 22)

theorem test_pr : PrimrecRel testBlock := by
  have hc := candidate_pr.comp (snd (α := RatMat 2))
  obtain ⟨hl,_,_,hr⟩ := parts hc
  exact ((valid_pr.comp fst).not.or ((block_pr.comp fst hc).and
    (nat_le.comp (succ.comp (nat_add.comp (list_length.comp hl) (list_length.comp hr)))
      (const 22)))).primrecRel

theorem test_total (M : RatMat 2) : ∃ n, testBlock M n := by
  by_cases hv : ValidLetter M
  · obtain ⟨b,hb,hl⟩ := block_exists hv.1 hv.2.1 (M := M) ⟨hv.2.2,rfl⟩
    exact ⟨Encodable.encode b,Or.inr (by simpa [candidate] using And.intro hb hl)⟩
  exact ⟨0,Or.inl hv⟩

def findBlock (M : RatMat 2) := candidate (Nat.find (test_total M))

theorem find_comp : Computable findBlock :=
  candidate_pr.to_comp.comp (Computable.find (P := testBlock)
    (PrimrecPred.computablePred test_pr) test_total)

theorem find_ok (hd : 0 < D) (he : D < 1) (hs : PlanarSpectrum M D) :
    BlockFor M (findBlock M) ∧ blockSize (findBlock M) ≤ 22 := by
  have hv : ValidLetter M := by rw [ValidLetter,hs.2]; exact ⟨hd,he,hs.1⟩
  exact (Nat.find_spec (test_total M)).resolve_left (not_not.mpr hv)

theorem map_pr {α β : Type} [Primcodable α] [Primcodable β] {f : α → β} (h : Primrec f) :
    Primrec (List.map f) := list_map (g := fun _ => f) Primrec.id (Primrec₂.mk (h.comp snd))

theorem toll_pr : Primrec toll :=
  rat_div.comp (const 1) (rat_mul.comp (const 2) (atM Primrec.id 0 0))

theorem fee_pr : Primrec fee :=
  have h := parts (Primrec.id (α := LetterBlock))
  rat_prod.comp ((map_pr toll_pr).comp
    (list_append.comp h.2.2.2 (list_cons.comp h.2.2.1 h.1)))

theorem gain_pr : Primrec₂ fun (K : ℕ) (l : List LetterBlock) =>
    K + 2 + ⌈2 / (l.map fee).prod^2⌉₊ := by
  apply Primrec₂.mk
  exact nat_add.comp (nat_add.comp fst (const _))
    (Calc.ceil.comp (rat_div.comp (const _) (qsq (rat_prod.comp ((map_pr fee_pr).comp snd)))))

theorem block_out : Primrec blockCode := by
  obtain ⟨hl,hs,ht,hr⟩ := parts (Primrec.id (α := LetterBlock))
  have hm := putList_pr (rect_out (m := 3) (d := 3))
  exact list_append.comp (list_append.comp (list_append.comp (list_append.comp
    (list_append.comp (natCode_pr.comp (list_length.comp hl)) (hm.comp hl))
      (rect_out.comp hs)) (rect_out.comp ht)) (natCode_pr.comp (list_length.comp hr))) (hm.comp hr)

end PolyCircuit
end OpenLoop
end
