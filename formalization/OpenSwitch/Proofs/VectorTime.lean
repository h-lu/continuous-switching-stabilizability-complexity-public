module

public import OpenSwitch.Proofs.RationalFold
public import OpenSwitch.Proofs.IntegerWitness
public import OpenSwitch.Proofs.ReadArrows

/-!
Encode short vector certificates and evaluate their rational quadratic forms in polynomial
time.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ : Type} {c : ι → Bits} {n j : ι → ℕ} {G : ∀ i, Graph (n i)}
  {M : ∀ i, RatMat (n i)} {a b : ι → ℚ} {r : ι → RawTable}

def readDigit (w : Bits) : Digit × Bits := (⟨(readNat w).1⟩,(readNat w).2)
def digits (n : ℕ) (w : Bits) : List Digit := (readMany readDigit n w).1
def vector (n : ℕ) (w : Bits) (i : Fin n) : ℕ := ((digits n w).getD i.val ⟨0⟩).val
def vectorCode {n : ℕ} (x : Fin n → ℕ) := (List.ofFn fun i => natCode (x i)).flatten

theorem vector_code {n : ℕ} (x : Fin n → ℕ) : vector n (vectorCode x) = x := by
  have h := readMany_code (c := natCode) (r := readDigit) (v := Digit.mk)
    (fun b s => by simp [readDigit]) x []
  simp only [List.append_nil] at h
  funext i
  simp [vector,vectorCode,digits,h]

def vectorBound (n k : ℕ) := n * (2*k+1)
theorem vector_bound {n k : ℕ} {x : Fin n → ℕ} (h : ∀ i, (x i).size ≤ k) :
    (vectorCode x).length ≤ vectorBound n k := by
  rw [vectorCode,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  have hl (i : Fin n) : (natCode (x i)).length ≤ 2*k+1 := by
    simp [natCode,frame,Nat.size_eq_bits_len]
    have hh := h i; omega
  simpa [vectorBound,Function.comp_def] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i)

theorem Works.digits {w : ι → Bits} (h : Works c w) (hn : Works c n) :
    Works c fun i => Timed.digits (n i) (w i) := by
  have hd : Reads c fun _ => readDigit :=
    ⟨fun _ s => by simp [readDigit,readNat],
      fun {_ _} _ {_} _ hl => hl.readBin.store.pair hl.afterFrame⟩
  exact (hd.manyWorks hn h).fst

def pairing {n : ℕ} (M : RatMat n) (z : Fin n → ℕ) :=
  ∑ i, (z i:ℚ)*(∑ j, M i j * (z j:ℚ))

theorem pairing_eq {n : ℕ} (M : RatMat n) (z : Fin n → ℕ) :
    (pairing M z : ℝ) = quad (realMat M) (fun i => z i) := by
  simp [pairing,quad,Matrix.mulVec,dotProduct,realMat]

theorem MatrixTime.dot {z : ∀ i, Fin (n i) → ℕ} (h : MatrixTime c M)
    (hz : ∀ {κ : Type} {d : κ → Bits} (r : κ → ι) (x : ∀ j, Fin (n (r j))),
      Fast d (fun i => c (r i)) → Works d (fun j => (x j).val) →
      Works d (fun j => (z (r j) (x j) : ℚ))) :
    Works c fun i => pairing (M i) (z i) := by
  unfold pairing
  refine Works.qsumFin h.len ?_
  intro d hd hx
  have hy := h.along Sigma.fst hd
  refine (hz (d := d) Sigma.fst Sigma.snd hd hx).qmul ?_
  refine Works.qsumFin hy.len ?_
  intro e he hj
  exact ((hy.along Sigma.fst he).get (x := fun z => z.1.2) (y := Sigma.snd)
    (hx.along Sigma.fst he) hj).qmul
    (hz (d := e) (fun k => k.1.1) Sigma.snd (he.trans (hd.sub Sigma.fst)) hj)

theorem MatrixTime.verify {w : ι → Bits} (h : MatrixTime c M) (hw : Works c w) :
    Works c fun i => pairing (M i) (vector (n i) (w i)) := by
  refine h.dot (z := fun i => vector (n i) (w i)) ?_
  intro κ d r x hd hx
  exact Works.natRat (((hw.digits h.len).along r hd).getD hx (Works.const (Digit.mk 0))).digit

def budget {n : ℕ} (M : RatMat n) := vectorBound n (ArrowProof.limitBits n (weight (rows M)))

theorem MatrixTime.budget (h : MatrixTime c M) : Works c fun i => Timed.budget (M i) := by
  have hn := h.len
  have hm := h.rows.wt
  have he := hm.add ((hm.mul hn).mul hn)
  have hd := ((hn.add he).mul hn).succ
  exact hn.mul (((Works.const 2).mul hd).succ)

end OpenLoop.Timed
end
