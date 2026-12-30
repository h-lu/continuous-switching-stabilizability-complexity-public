module

public import OpenSwitch.Proofs.EquationNet

/-!
List representations of integer polynomials with explicit substitution, support and degree
bounds.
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


variable {α β : Type}
def revar (f : α → β) (P : SumR α) : SumR β := P.map fun t => (t.1,t.2.map f)
def Supported (n : ℕ) (P : SumR ℕ) := ∀ t ∈ P, ∀ i ∈ t.2, i < n
def constR (z : ℤ) : SumR α := [(z,[])]
def varR (i : α) : SumR α := [(1,[i])]
def prodR (P Q : SumR α) := P.flatMap fun t => Q.map fun u => (t.1*u.1,t.2++u.2)
def sqR (P : SumR α) := prodR P P
def scl (z : ℤ) (P : SumR α) := prodR (constR z) P
def diffR (P Q : SumR α) := P ++ scl (-1) Q

@[simp] theorem val_nil (x : α → ℝ) : val [] x = 0 := rfl
@[simp] theorem val_cons (t : Term α) (P : SumR α) (x : α → ℝ) :
    val (t::P) x = term x t + val P x := rfl
@[simp] theorem val_append (P Q : SumR α) (x : α → ℝ) :
    val (P++Q) x = val P x + val Q x := by simp [val]
theorem val_flatMap (l : List β) (f : β → SumR α) (x : α → ℝ) :
    val (l.flatMap f) x = (l.map fun b => val (f b) x).sum := by
  induction l <;> simp [*]
@[simp] theorem val_const (x : α → ℝ) (z : ℤ) : val (constR z) x = z := by
  simp [constR,term]
@[simp] theorem val_var (x : α → ℝ) (i : α) : val (varR i) x = x i := by
  simp [varR,term]
@[simp] theorem val_prod (P Q : SumR α) (x : α → ℝ) :
    val (prodR P Q) x = val P x * val Q x := by
  rw [prodR,val_flatMap,← show (P.map (term x)).sum = val P x from rfl,← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [val,List.map_map,val,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro u hu
  simp [term]
  ring
@[simp] theorem val_sq (P : SumR α) (x : α → ℝ) : val (sqR P) x = val P x ^ 2 := by
  simp [sqR,sq]
@[simp] theorem val_scl (P : SumR α) (x : α → ℝ) (z : ℤ) : val (scl z P) x = z * val P x := by
  simp [scl]
@[simp] theorem val_diff (P Q : SumR α) (x : α → ℝ) :
    val (diffR P Q) x = val P x - val Q x := by simp [diffR,sub_eq_add_neg]

@[simp] theorem val_revar (f : α → β) (P : SumR α) (x : β → ℝ) :
    val (revar f P) x = val P (x ∘ f) := by simp [val,revar,Function.comp_def,term]; rfl

theorem agree (P : SumR α) {x y : α → ℝ} (h : ∀ t ∈ P, ∀ i ∈ t.2, x i = y i) :
    val P x = val P y := by
  apply congrArg List.sum
  exact List.map_congr_left fun t ht => by rw [term,term,List.map_congr_left (h t ht)]

variable {P Q : SumR α}
theorem Low.mono (h : Low n P) (he : n ≤ m) : Low m P := fun t ht => (h t ht).trans he
theorem Low.append (h : Low n P) (g : Low n Q) : Low n (P++Q) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (h t) (g t)
theorem Low.prod (h : Low n P) (g : Low m Q) : Low (n+m) (prodR P Q) := by
  intro t ht
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  simp only [List.length_append]
  exact Nat.add_le_add (h a ha) (g b hb)
theorem Low.revar (h : Low n P) (f : α → β) : Low n (StrictReal.revar f P) := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  simpa using h a ha
theorem Supported.append {P Q : SumR ℕ} (h : Supported n P) (g : Supported n Q) :
    Supported n (P++Q) := fun t ht => (List.mem_append.mp ht).elim (h t) (g t)
theorem Supported.prod {P Q : SumR ℕ} (h : Supported n P) (g : Supported n Q) :
    Supported n (prodR P Q) := by
  intro t ht
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  intro i hi
  exact (List.mem_append.mp hi).elim (h a ha i) (g b hb i)

end StrictReal
end OpenLoop
end
