module

public import OpenSwitch.Proofs.StrictTest

/-!
Write the chain of squares and the coercive penalty as a sparse integer polynomial.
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


variable {k l : ℕ}
def column (n i : ℕ) := varR (n+i)
def chain (n l : ℕ) :=
  sqR (diffR (scl 2 (column n 0)) (constR 1)) ++
    (List.range l).flatMap fun i => sqR (diffR (column n (i+1)) (sqR (column n i)))

def coercion (n : ℕ) : SumR ℕ :=
  (List.range n).flatMap fun i => [(1,List.replicate 6 i)]

def test (n k l : ℕ) (P : SumR ℕ) :=
  let u := sqR (column n k)
  let v := sqR (column n l)
  diffR (scl 10000 (chain n l) ++ sqR v ++
    prodR u (scl 6 P ++ prodR v (coercion n))) v

theorem eval_range (n : ℕ) (P : ℕ → SumR ℕ) (x : ℕ → ℝ) :
    val ((List.range n).flatMap P) x = ∑ i ∈ Finset.range n, val (P i) x := by
  rw [val_flatMap,← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext i
  simp

theorem eval_chain (n l : ℕ) (x : ℕ → ℝ) :
    val (chain n l) x = defect (fun i => x (n+i)) l := by
  simp [chain,column,defect,eval_range]

theorem eval_coercion (n : ℕ) (x : ℕ → ℝ) :
    val (coercion n) x = penalty (n:=n) (fun i => x i) := by
  simp [coercion,eval_range,term,penalty,Fin.sum_univ_eq_sum_range (fun i => x i ^ 6)]
  apply Finset.sum_congr rfl; intro i _; ring

def clip (h : 0 < n) (i : ℕ) : Fin n := ⟨i%n,Nat.mod_lt _ h⟩
theorem clipped (h : 0 < n) {P : SumR ℕ} (he : Supported n P) (x : ℕ → ℝ) :
    val P x = val (revar (clip h) P) (fun i => x i) := by
  rw [val_revar]
  apply agree
  intro t ht i hi
  simp [clip,Nat.mod_eq_of_lt (he t ht i hi)]

@[simp] theorem mag_revar {α β : Type} (f : α → β) (P : SumR α) :
    magnitude (revar f P) = magnitude P := by simp [magnitude,revar,Function.comp_def]

theorem eval_test (h : 0 < n) {P : SumR ℕ} (he : Supported n P) (x : ℕ → ℝ) :
    val (test n k l P) x = strictCost (revar (clip h) P) k l
      (fun i => x i) (fun i => x (n+i)) := by
  simp only [test,val_diff,val_append,val_scl,eval_chain,eval_coercion,val_prod,val_sq,
    column,val_var,strictCost,clipped h he x]
  norm_num
  ring

def extend (x : Point n) (y : ℕ → ℝ) (i : ℕ) :=
  if h : i < n then x ⟨i,h⟩ else y (i-n)
@[simp] theorem extend_first (x : Point n) (y : ℕ → ℝ) (i : Fin n) :
    extend x y i = x i := by simp [extend,i.isLt]
@[simp] theorem extend_last (x : Point n) (y : ℕ → ℝ) (i : ℕ) :
    extend x y (n+i) = y i := by simp [extend]
@[simp] theorem clip_ext (x : Point n) (y : ℕ → ℝ) :
    extend x y ∘ Fin.val = x := by ext; simp

theorem test_iff {P : SumR ℕ} (h : 0 < n) (he : Supported n P)
    (hp : Low 4 P) (hn : ∀ x, 0 ≤ val P x) (hl : Sufficient n (magnitude P) k l) :
    (∃ x, val (test n k l P) x < 0) ↔ ∃ x, val P x = 0 := by
  let Q := revar (clip h) P
  have hq : Nonneg Q := by intro x; unfold Q; rw [val_revar]; apply hn
  have hh := strict_iff (hp.revar (clip h)) hq (k:=k) (l:=l) (by simpa using hl)
  constructor
  · rintro ⟨x,hx⟩
    rw [eval_test h he] at hx
    obtain ⟨u,hu⟩ := hh.mp ⟨_,_,hx⟩
    exact ⟨extend u (fun _ => 0),by rw [clipped h he]; simpa only [extend_first] using hu⟩
  · rintro ⟨x,hx⟩
    rw [clipped h he] at hx
    obtain ⟨u,y,ht⟩ := hh.mpr ⟨_,hx⟩
    exact ⟨extend u y,by rw [eval_test h he]; simpa only [extend_first,extend_last] using ht⟩

end StrictReal
end OpenLoop
end
