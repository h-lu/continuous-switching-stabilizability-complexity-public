module

public import OpenSwitch.Proofs.ReadArrows
public import Mathlib.Data.List.OfFn

/-!
Convert between graph bit strings and rational graph tables in both directions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ : Type} {c : ι → Bits} {n j : ι → ℕ} {G : ∀ i, Graph (n i)}
  {M : ∀ i, RatMat (n i)} {a b : ι → ℚ} {r : ι → RawTable}

def adjacency (n : ℕ) (w : Bits) : Graph n :=
  fun i k => w.getD (i.val*n + k.val) false

def flatGraph {n : ℕ} (G : Graph n) (i : Fin (n*n)) :=
  G (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem flatGraph_eq {n : ℕ} (G : Graph n) : List.ofFn (flatGraph G) = (graphBits G).flatten := by
  rw [List.ofFn_mul]
  unfold graphBits
  congr 2
  funext i
  congr 1
  funext j
  have he : flatGraph G (finProdFinEquiv (i,j)) = G i j := by simp [flatGraph]
  convert he using 2
  apply Fin.ext
  simp [finProdFinEquiv,add_comm,mul_comm]

@[simp] theorem adjacency_eq {n : ℕ} (G : Graph n) :
    adjacency n (graphBits G).flatten = G := by
  rw [← flatGraph_eq]
  funext i j
  have he := getD_ofFn (flatGraph G) (finProdFinEquiv (i,j)) false
  simp only [flatGraph,Equiv.symm_apply_apply] at he
  have hx : (finProdFinEquiv (i,j)).val = i.val*n+j.val := by
    simp [finProdFinEquiv,add_comm,mul_comm]
  rw [hx] at he
  exact he

theorem Works.adjacency {w : ι → Bits} (h : Works c w) (hn : Works c n) :
    GraphTime c (n := n) (fun i => Timed.adjacency (n i) (w i)) := by
  refine GraphTime.make hn ?_
  intro κ d r x y hd hx hy
  exact (h.along r hd).getD ((hx.mul (hn.along r hd)).add hy) (Works.const false)

def toGraphTable (w : Bits) : Bits :=
  let u := readNat w
  let v := readNat u.2
  let n := min u.1 w.length
  let j := min v.1 w.length
  encode (graphTable (adjacency n v.2) j)

def toGraphCode (w : Bits) := graphCode (recoverG (capped w)) (recoverJ (capped w))

theorem toGraphTable_poly : Poly toGraphTable := by
  have h := Works.self Bits
  exact ((h.afterFrame.afterFrame.adjacency (h.readBin.cap h.length)).table
    (h.afterFrame.readBin.cap h.length)).encode.poly

theorem toGraphCode_poly : Poly toGraphCode :=
  ((Works.self Bits).capped.recoverG.code (Works.self Bits).capped.recoverJ).poly

theorem graph_conversion : GraphConversion := by
  refine ⟨_,_,toGraphTable_poly,toGraphCode_poly,?_⟩
  intro n j G hg hj hjn
  have hn : 0 < n := by omega
  constructor
  · have he : graphCode G j = natCode n ++ (natCode j ++ (graphBits G).flatten) :=
      List.append_assoc .. 
    have hl : n ≤ (graphCode G j).length := by
      rw [he,← flatGraph_eq,List.length_append,List.length_append,List.length_ofFn]
      have hh := Nat.le_mul_of_pos_right n hn
      omega
    have ha : readNat (graphCode G j) = (n,natCode j ++ (graphBits G).flatten) := by
      rw [he,readNat_code]
    unfold toGraphTable
    rw [ha]
    simp only [readNat_code,min_eq_left (hjn.trans hl)]
    rw [min_eq_left hl,adjacency_eq]
  · unfold toGraphCode
    rw [capped_encode _ hn (Nat.succ_pos _),j_raw hj hjn,g_raw hg]
    rfl

end OpenLoop.Timed
end
