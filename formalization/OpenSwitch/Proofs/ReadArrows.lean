module

public import OpenSwitch.Proofs.ArrowTable

/-!
Recover arrow parameters and graph data from the designated entries of an encoded table.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ : Type} {c : ι → Bits} {n j : ι → ℕ} {G : ∀ i, Graph (n i)}
  {M : ∀ i, RatMat (n i)} {a b : ι → ℚ} {r : ι → RawTable}

def fieldAt (R : RawTable) (k i j : ℕ) := entry (R.2.2.getD k []) i j
def recoverA (R : RawTable) := -fieldAt R 0 0 0
def recoverB (R : RawTable) := -fieldAt R 0 R.1 R.1
def recoverM (R : RawTable) : RatMat R.1 :=
  Matrix.of fun i j => fieldAt R j.val i.val R.1
def recoverJ (R : RawTable) := min ((recoverB R)⁻¹.num.natAbs+1) R.1
def recoverG (R : RawTable) : Graph R.1 := fun i j =>
  decide (i.val ≠ j.val ∧ recoverM R i j = 1)

section
variable {n j : ℕ} {G : Graph n} {M : RatMat n} {a b : ℚ}
theorem field_raw {d : ℕ} (L : Table n d) (k : Fin n) (i j : Fin d) :
    fieldAt (rawTable L) k.val i.val j.val = L k i j := by
  simp [fieldAt,rawTable]

theorem a_raw (hn : 0 < n) :
    recoverA (rawTable (array M a b)) = a := by
  let i : Fin n := ⟨0,hn⟩
  unfold recoverA
  refine (congrArg Neg.neg (field_raw (array M a b) i i.castSucc i.castSucc)).trans ?_
  simp [array,arrow]

theorem b_raw (hn : 0 < n) :
    recoverB (rawTable (array M a b)) = b := by
  unfold recoverB
  change -fieldAt (rawTable (array M a b)) 0 n n = b
  refine (congrArg Neg.neg (field_raw (array M a b) ⟨0,hn⟩ (Fin.last n) (Fin.last n))).trans ?_
  simp [array,arrow]

theorem m_raw : recoverM (rawTable (array M a b)) = M := by
  apply Matrix.ext
  intro i j
  change Fin n at i j
  change fieldAt (rawTable (array M a b)) j.val i.val n = _
  refine (field_raw (array M a b) j i.castSucc (Fin.last n)).trans ?_
  simp [array,arrow,mul_unit]

theorem j_raw (hj : 2 ≤ j) (hjn : j ≤ n) :
    recoverJ (rawTable (graphTable G j)) = j := by
  have hb : (graphB j)⁻¹ = ((j-1:ℕ) : ℚ) := by
    rw [graphB,one_div,inv_inv,Nat.cast_sub (by omega),Nat.cast_one]
  change min ((recoverB (rawTable (array (graphM G) 1 (graphB j))))⁻¹.num.natAbs+1) n = j
  rw [b_raw (by omega),hb,Rat.num_natCast,Int.natAbs_natCast]
  omega

theorem g_raw (hg : Simple G) :
    recoverG (rawTable (graphTable G j)) = G := by
  funext i k
  change Fin n at i k
  change decide (i.val ≠ k.val ∧
    recoverM (rawTable (array (graphM G) 1 (graphB j))) i k = 1) = G i k
  rw [m_raw]
  by_cases hi : i = k
  · simp [hi,hg.1]
  · simp [graphM,← Fin.ext_iff,hi]
end

namespace Works
theorem fieldAt {k : ι → ℕ} (h : Works c r) (hk : Works c k) (hi : Works c n) (hj : Works c j) :
    Works c fun i => Timed.fieldAt (r i) (k i) (n i) (j i) :=
  (h.snd.snd.getD hk (const [])).entry hi hj
theorem recoverA (h : Works c r) : Works c fun i => Timed.recoverA (r i) :=
  (h.fieldAt (const 0) (const 0) (const 0)).qneg
theorem recoverB (h : Works c r) : Works c fun i => Timed.recoverB (r i) :=
  (h.fieldAt (const 0) h.fst h.fst).qneg
theorem recoverM (h : Works c r) :
    MatrixTime c (n := fun i => (r i).1) (fun i => Timed.recoverM (r i)) := by
  refine MatrixTime.make h.fst ?_
  intro κ d f x y hd hx hy
  have hh := h.along f hd
  exact hh.fieldAt hy hx hh.fst
theorem recoverJ (h : Works c r) : Works c fun i => Timed.recoverJ (r i) :=
  (h.recoverB.qinv.num.mag.add (Bin.const 1)).cap h.fst
theorem recoverG (h : Works c r) :
    GraphTime c (n := fun i => (r i).1) (fun i => Timed.recoverG (r i)) := by
  refine GraphTime.make h.fst ?_
  intro κ d f x y hd hx hy
  exact ((hx.same hy).not.and (((h.recoverM.along f hd).get (x := x) (y := y)
    hx hy).qeq (const 1))).dec
end Works

end OpenLoop.Timed
end
