module

public import OpenSwitch.Proofs.SumMatrix
/-! Closure of rational commuting matrix coefficients under addition and multiplication. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Coefficient

variable {I J : Type} [Fintype I] [Fintype J] {f g : ℕ → Vec m → ℝ}

def velocity (L : Fin m → Matrix I I ℚ) (t : Vec m) (x : I → ℝ) (i : I) :=
  ∑ k, t k * (toField ℝ (L k)).mulVec x i

structure Model (I : Type) [Fintype I] (f : ℕ → Vec m → ℝ) where
  L : Fin m → Matrix I I ℚ
  comm : ∀ i j, Commute (toField ℝ (L i)) (toField ℝ (L j))
  pure : ∀ i, Pure (toField ℂ (L i))
  init : I → ℚ
  row : ℕ → I → ℚ
  effective : ∀ i, Primrec (fun e => row e i)
  state : Vec m → ℝ → I → ℝ
  start : ∀ t i, state t 0 i = init i
  dynamics : ∀ t r i, HasDerivAt (fun s => state t s i) (velocity L t (state t r) i) r
  readout : ∀ e t, (∑ i, (row e i:ℝ) * state t 1 i) = f e t

def Represented (f : ℕ → Vec m → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Nonempty I ∧ Nonempty (Model I f)

def Model.plus (A : Model I f) (B : Model J g) : Model (I ⊕ J) (fun e t => f e t + g e t) where
  L := fun k => direct (A.L k) (B.L k)
  comm := fun i j => by rw [cast_direct,cast_direct]; exact direct_commute (A.comm i j) (B.comm i j)
  pure := fun i => by rw [cast_direct]; exact (A.pure i).directPure (B.pure i)
  init := Sum.elim A.init B.init
  row := fun e => Sum.elim (A.row e) (B.row e)
  effective := by
    rintro (i|j)
    · exact A.effective i
    · exact B.effective j
  state := fun t r => Sum.elim (A.state t r) (B.state t r)
  start := by
    rintro t (i|j)
    · exact A.start _ _
    · exact B.start _ _
  dynamics := by
    rintro t r (i|j)
    · simp only [velocity,cast_direct,direct_inl,Sum.elim_inl]
      exact A.dynamics _ _ _
    · simp only [velocity,cast_direct,direct_inr,Sum.elim_inr]
      exact B.dynamics _ _ _
  readout := by
    intro e t
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,A.readout,B.readout]

def Model.times (A : Model I f) (B : Model J g) : Model (I × J) (fun e t => f e t * g e t) where
  L := fun k => tensor (A.L k) (B.L k)
  comm := fun i j => by rw [cast_tensor,cast_tensor]; exact tensor_commute (A.comm i j) (B.comm i j)
  pure := fun i => by rw [cast_tensor]; exact (A.pure i).tensorPure (B.pure i)
  init := fun p => A.init p.1 * B.init p.2
  row := fun e p => A.row e p.1 * B.row e p.2
  effective := fun p => Primrec.rat_mul.comp (A.effective p.1) (B.effective p.2)
  state := fun t r p => A.state t r p.1 * B.state t r p.2
  start := by intro t i; rw [A.start,B.start,Rat.cast_mul]
  dynamics := by
    rintro t r ⟨i,j⟩
    convert (A.dynamics t r i).fun_mul (B.dynamics t r j) using 1
    simp only [velocity,cast_tensor]
    simp only [tensor,Matrix.add_mulVec,Pi.add_apply,row_apply,col_apply,
      Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hA : (fun l => A.state t r l * B.state t r j) = B.state t r j • A.state t r :=
      funext fun _ => mul_comm _ _
    have hB : (fun l => A.state t r i * B.state t r l) = A.state t r i • B.state t r := rfl
    rw [hA,hB,Matrix.mulVec_smul,Matrix.mulVec_smul,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul]
    ring
  readout := by
    intro e t
    rw [← A.readout,← B.readout,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Rat.cast_mul]
    ring

namespace Represented

theorem add (hf : Represented f) (hg : Represented g) : Represented (fun e t => f e t + g e t) := by
  obtain ⟨I,hI,hI',⟨A⟩⟩ := hf
  obtain ⟨J,hJ,hJ',⟨B⟩⟩ := hg
  exact ⟨I ⊕ J,inferInstance,inferInstance,⟨A.plus B⟩⟩

theorem mul (hf : Represented f) (hg : Represented g) : Represented (fun e t => f e t * g e t) := by
  obtain ⟨I,hI,hI',⟨A⟩⟩ := hf
  obtain ⟨J,hJ,hJ',⟨B⟩⟩ := hg
  exact ⟨I × J,inferInstance,inferInstance,⟨A.times B⟩⟩

theorem congr (hf : Represented f) (h : ∀ e t, f e t = g e t) : Represented g :=
  (show f = g from funext fun e => funext (h e)) ▸ hf

theorem rational {c : ℕ → ℚ} (hc : Primrec c) : Represented (m := m) (fun e _ => (c e:ℝ)) := by
  refine ⟨Unit,inferInstance,inferInstance,⟨⟨fun _ => 0,?_,?_,fun _ => 1,fun e _ => c e,
    fun _ => hc,fun _ _ _ => 1,?_,?_,?_⟩⟩⟩
  · intro i j; rw [cast_zero]
  · intro i; rw [cast_zero]; exact Pure.zero
  · simp
  · intro t r i; simpa [velocity] using hasDerivAt_const r (1:ℝ)
  · simp

theorem const (c : ℤ) : Represented (m := m) (fun _ _ => (c:ℝ)) := by
  simpa using (rational (m := m) (Primrec.const (c:ℚ)))

theorem zero : Represented (m := m) (fun _ _ => 0) := by simpa using const (m := m) 0
theorem one : Represented (m := m) (fun _ _ => 1) := by simpa using const (m := m) 1

theorem neg (hf : Represented f) : Represented (fun e t => -f e t) := by
  simpa using (const (-1)).mul hf

theorem sub (hf : Represented f) (hg : Represented g) : Represented (fun e t => f e t - g e t) :=
  by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Represented f) (k : ℕ) : Represented (fun e t => f e t ^ k) := by
  induction k with
  | zero => simpa using one (m := m)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type} (s : Finset ι) (F : ι → ℕ → Vec m → ℝ)
    (hF : ∀ i ∈ s, Represented (F i)) : Represented (fun e t => ∑ i ∈ s, F i e t) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (m := m)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert,Finset.sum_insert hi] at hF ⊢
    exact hF.1.add (ih hF.2)

theorem prod {ι : Type} (s : Finset ι) (F : ι → ℕ → Vec m → ℝ)
    (hF : ∀ i ∈ s, Represented (F i)) : Represented (fun e t => ∏ i ∈ s, F i e t) := by
  induction s using Finset.induction_on with
  | empty => simpa using one (m := m)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert,Finset.prod_insert hi] at hF ⊢
    exact hF.1.mul (ih hF.2)

end Represented
end Coefficient
end OpenLoop
end
