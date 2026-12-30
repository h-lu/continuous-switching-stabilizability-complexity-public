module

public import OpenSwitch.Proofs.MonomialBasis

/-!
Reduce high powers using stationarity and bound the polynomial rows representing the objective.

A fifth power of one coordinate can be replaced by a derivative of the quartic multiplied by
the weight. This lowers total degree on the stationary locus. A word of length greater than 4n
contains such a factor, so rows indexed by the finite set of padded words suffice.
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


open Polynomial
/-- A bounded polynomial row representing a scalar on the stationary locus. -/
def Row (P : Form n) (k : ℕ) (f : ℝ → Point n → ℝ) :=
  ∃ a : Idx n → IPoly, (∀ i, mass (a i) ≤ k) ∧
    ∀ w x, Stationary P w x → f w x = ∑ i, atReal w (a i) * entries x i

namespace Row
variable {P : Form n} {k b : ℕ} {f g : ℝ → Point n → ℝ}

theorem weaken (h : Row P k f) (e : k ≤ b) : Row P b f :=
  let ⟨a,ha,he⟩ := h
  ⟨a,fun i => (ha i).trans e,he⟩
theorem replace (h : Row P k f) (e : ∀ w x, Stationary P w x → g w x = f w x) :
    Row P k g :=
  let ⟨a,ha,he⟩ := h
  ⟨a,ha,fun w x hx => (e w x hx).trans (he w x hx)⟩
theorem zero : Row P 0 (fun _ _ => 0) :=
  ⟨fun _ => 0,by simp,by simp⟩
theorem add (h : Row P k f) (l : Row P b g) : Row P (k+b) fun w x => f w x + g w x := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨a',ha',he'⟩ := l
  refine ⟨fun i => a i + a' i,fun i => (Mass.add ..).trans (Nat.add_le_add (ha i) (ha' i)),
    fun w x hx => ?_⟩
  simp only [he w x hx,he' w x hx,map_add,add_mul,Finset.sum_add_distrib]

theorem mul (u : IPoly) (h : Row P k f) :
    Row P (mass u * k) fun w x => atReal w u * f w x := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨fun i => u * a i,fun i => (Mass.mul ..).trans (Nat.mul_le_mul_left _ (ha i)),
    fun w x hx => ?_⟩
  simp only [he w x hx,map_mul,Finset.mul_sum,mul_assoc]

theorem basic {l : Word n} (h : l.length ≤ 4*n) : Row P 1 fun _ => mono l := by
  obtain ⟨a,rfl⟩ := word_all l h
  refine ⟨fun i => if i = a then 1 else 0,fun i => ?_,fun w x _ => ?_⟩
  · by_cases e : i = a <;> simp [e]
  · simp [ite_mul,entries]

theorem combine (Q : Form n) (l : Word n)
    (h : ∀ a ∈ Q, Row P k (fun _ => mono (a.2++l))) :
    Row P (magnitude Q*k) (fun _ x => val Q x * mono l x) := by
  induction Q with
  | nil => simpa using (zero (P:=P))
  | cons a Q ih =>
    have ht := (h a (by simp)).mul (C a.1)
    rw [mass_C,mass_int] at ht
    rw [mag_cons,add_mul]
    refine (ht.add (ih fun t ht => h t (List.mem_cons_of_mem _ ht))).replace fun w x _ => ?_
    simp only [val_cons,term,real_C,mono_append]
    unfold mono
    ring

theorem reduce (hP : Low 4 P) (j : ℕ) {l : Word n} (h : l.length ≤ 4*n+j) :
    Row P ((1+4*magnitude P)^j) (fun _ => mono l) := by
  induction j generalizing l with
  | zero => rw [pow_zero]; exact basic (by omega)
  | succ j ih =>
    by_cases he : l.length ≤ 4*n
    · exact (basic he).weaken (one_le_pow₀ (by omega))
    obtain ⟨i,v,hv,hx⟩ := peel_five (lt_of_not_ge he)
    have hr := combine (P:=P) (k:=(1+4*magnitude P)^j) (gradient P i) v (by
      intro a ha
      apply ih
      have hl := low_gradient hP i a ha
      rw [List.length_append]; omega)
    have ht := hr.mul (-X)
    rw [Mass.neg,mass_X,one_mul] at ht
    refine (ht.weaken ?_).replace ?_
    · rw [pow_succ']
      exact Nat.mul_le_mul_right _ ((mag_gradient hP i).trans (Nat.le_add_left ..))
    · intro w x he
      rw [hx,he i,map_neg,real_X]
      ring


theorem sum {α : Type} [Fintype α] (F : α → ℝ → Point n → ℝ)
    (h : ∀ i, Row P k (F i)) : Row P (Fintype.card α * k) fun w x => ∑ i, F i w x := by
  choose a ha he using h
  refine ⟨fun j => ∑ i, a i j,fun j => ?_,fun w x hx => ?_⟩
  · refine (mass_sum ..).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => mass (a i j)) k
      (fun i _ => ha i j)
  · simp only [fun i => he i w x hx,map_sum,Finset.sum_mul]
    exact Finset.sum_comm
end Row

def rowLimit (n m : ℕ) := 6 * (m*(1+4*m)^6) + n*(1+4*m)^6

theorem objective_row {P : Form n} (h : Low 4 P) (a : Idx n) :
    Row P (rowLimit n (magnitude P)) fun w x => objective P w x * entries x a := by
  have he := word_short a
  let b := (1+4*magnitude P)^6
  have hf := Row.combine (P:=P) (k:=b) P (word a) fun t ht => Row.reduce h 6
    (by rw [List.length_append]; have := h t ht; omega)
  have hg := Row.sum (P:=P) (k:=b)
    (fun i : Fin n => fun _ => mono (List.replicate 6 i ++ word a))
    (fun i => Row.reduce h 6 (by rw [List.length_append,List.length_replicate]; omega))
  rw [Fintype.card_fin] at hg
  have hh := (hf.mul X).mul (C (6:ℤ))
  rw [mass_C,mass_int,mass_X,one_mul] at hh
  refine (hh.add hg).replace fun w x _ => ?_
  simp only [entries,objective,penalty,mono_append,mono_rep,real_X,real_C,add_mul,Finset.sum_mul]
  push_cast
  ring

theorem critical_matrix {P : Form n} (h : Low 4 P) :
    ∃ A : Matrix (Idx n) (Idx n) IPoly, (∀ i j, mass (A i j) ≤ rowLimit n (magnitude P)) ∧
      ∀ w x, Stationary P w x → atPair w (objective P w x) (equation A).det = 0 := by
  choose a ha he using objective_row h
  exact ⟨Matrix.of a,ha,fun w x hx => equation_zero (nonzero_entries x) (fun i => he i w x hx)⟩

end StrictReal
end OpenLoop
end
