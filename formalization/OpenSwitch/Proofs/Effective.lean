module

public import OpenSwitch.Proofs.Verifier
public import OpenSwitch.Proofs.RankOne
/-! Uniform operations on fixed finite rational data. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

section
variable {α β : Type} [Primcodable α] [Primcodable β]

theorem comp_ofFn {v : α → Fin n → β} (h : ∀ i, Computable fun e => v e i) :
    Computable fun e => List.ofFn (v e) := by
  induction n with
  | zero => simpa using (Computable.const (α := α) ([] : List β))
  | succ n ih =>
    simpa only [List.ofFn_succ] using Primrec.list_cons.to_comp.comp (h 0)
      (ih (v := fun e i => v e i.succ) (fun i => h i.succ))

theorem comp_sum {ι : Type} (s : Finset ι) {f : α → ι → ℚ}
    (h : ∀ i ∈ s, Computable fun e => f e i) :
    Computable fun e => ∑ i ∈ s, f e i := by
  induction s using Finset.induction_on with
  | empty => simpa using (Computable.const (α := α) (0:ℚ))
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert,Finset.sum_insert hi] at h ⊢
    exact Primrec.rat_add.to_comp.comp h.1 (ih h.2)

theorem comp_rectCode {A : α → Matrix (Fin m) (Fin n) ℚ}
    (h : ∀ i j, Computable fun e => A e i j) : Computable fun e => rectCode (A e) := by
  have ho := comp_ofFn (v := fun e i => List.ofFn (A e i)) (fun i => comp_ofFn (h i))
  refine ((putList_pr (putList_pr ratCode_pr)).to_comp.comp ho).of_eq ?_
  intro e; simp [putList,rectCode,Function.comp_def]

theorem comp_matmul {A B : α → RatMat d}
    (h : ∀ i j, Computable fun e => A e i j)
    (g : ∀ i j, Computable fun e => B e i j) (i j : Fin d) :
    Computable fun e => (A e * B e) i j := by
  simp only [Matrix.mul_apply]
  apply comp_sum
  intro k _
  exact Primrec.rat_mul.to_comp.comp (h i k) (g k j)

end

theorem effective_of_entries {T : ℕ → Table m d}
    (h : ∀ i j k, Computable fun e => T e i j k) : EffectiveTable T := by
  have ht := comp_ofFn (v := fun e i => rows (T e i))
    (fun i => comp_ofFn (v := fun e j => List.ofFn (T e i j)) (fun j => comp_ofFn (h i j)))
  exact (put_pr.to_comp.comp ((Computable.const m).pair ((Computable.const d).pair ht))).of_eq
    fun e => put_raw (T e)

theorem EffectiveTable.entry {T : ℕ → Table m d} (h : EffectiveTable T)
    (i : Fin m) (j k : Fin d) : Computable fun e => T e i j k := by
  have hh : Primrec (fun s => OpenLoop.entry ((parse s).2.2.getD i.val []) j.val k.val) :=
    entry_pr ((Primrec.list_getD []).comp
      (Primrec.snd.comp (Primrec.snd.comp parse_pr)) (Primrec.const _))
      (Primrec.const _) (Primrec.const _)
  exact (hh.to_comp.comp h).of_eq fun e => by simp [rawTable]

theorem EffectiveVector.iff {v : ℕ → QVec d} :
    EffectiveVector v ↔ ∀ i, Computable fun e => v e i := by
  constructor
  · intro h i
    have hh : Primrec (fun b => (readMany readRat d b).1.getD i.val 0) :=
      (Primrec.list_getD _).comp (Primrec.fst.comp (readMany_pr
        (readRat_pr.comp Primrec.snd).to₂ (Primrec.const _) Primrec.id)) (Primrec.const _)
    refine (hh.to_comp.comp h).of_eq fun e => ?_
    have ht : readMany readRat d (vectorCode (v e)) = (List.ofFn (v e),[]) := by
      simpa [vectorCode] using readMany_code (v := id) readRat_code (v e) []
    rw [ht]
    exact getD_ofFn _ _ _
  · intro h
    exact ((putList_pr ratCode_pr).to_comp.comp (comp_ofFn h)).of_eq fun e => by
      simp [putList,vectorCode,Function.comp_def]

theorem effective_append {T : ℕ → Table m d} {C : ℕ → RatMat d} (h : EffectiveTable T)
    (hc : ∀ i j, Computable fun e => C e i j) :
    EffectiveTable (fun e => appendMode (T e) (C e)) := by
  apply effective_of_entries
  intro i j k
  cases i using Fin.lastCases with
  | last => simpa using hc j k
  | cast i => simpa using h.entry i j k

end OpenLoop
end
