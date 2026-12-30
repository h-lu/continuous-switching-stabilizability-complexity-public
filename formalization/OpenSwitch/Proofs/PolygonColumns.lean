module

public import OpenSwitch.Proofs.Blueprint

/-!
Check the time columns and compatibility data of the two permitted operations at each slot.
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

variable {h : ℕ} {P : Preset m n h} {A : Table m 2} {i j k : Fin n} {s : Fin h}

def chosen (e : EdgeSpec m) (b : Bool) :=
  if b then (e.secondOp.map Prod.snd).getD e.firstOp else e.firstOp

def columnOK (E : ℚ) (e : EdgeSpec m) (b : Bool) :=
  ∃ (v : Vec 2) (θ : ℝ), length₂ v = 1 ∧ 0 < θ ∧
    realMat (chosen e b) = boost v θ ∧
    (e.amplifier = true → Real.exp θ = (E : ℝ)) ∧
    (if e.amplifier = true ∨ e.secondOp.isSome = true then asReal (columnFor E e) = v
    else asReal (columnFor E e) = Real.sinh θ • v ∨
      ((v 0 = 0 ∨ v 1 = 0) ∧ asReal (columnFor E e) = v))

theorem common_column (E : ℚ) (b : Bool) (H : RatMat 3) (h : IsBoost H) :
    columnOK E (commonEdge m H) b := by
  obtain ⟨v,θ,hv,ht,he⟩ := h
  refine ⟨v,θ,hv,ht,by simpa [chosen,commonEdge] using he,by simp [commonEdge],?_⟩
  simp only [commonEdge,Option.isSome_none,Bool.false_eq_true,or_self,↓reduceIte]
  left
  ext i
  fin_cases i
  · exact congrFun (congrFun he 0) 1
  · exact congrFun (congrFun he 0) 2

theorem boost_col {H : RatMat 3} {v : Vec 2} {θ : ℝ}
    (ht : 0 < θ) (he : realMat H = boost v θ) (hE : Real.exp θ = (E : ℝ)) :
    asReal (((E-E⁻¹)/2)⁻¹ • ![H 0 1,H 0 2]) = v := by
  have hu : (((E-E⁻¹)/2:ℚ):ℝ) = Real.sinh θ := by
    push_cast
    rw [Real.sinh_eq,Real.exp_neg,hE]
  have hs := Real.sinh_pos_iff.mpr ht
  ext i
  change (((((E-E⁻¹)/2)⁻¹:ℚ) * _ : ℚ):ℝ) = _
  rw [Rat.cast_mul,Rat.cast_inv,hu,inv_mul_eq_div,div_eq_iff hs.ne',mul_comm]
  fin_cases i
  · exact congrFun (congrFun he 0) 1
  · exact congrFun (congrFun he 0) 2

theorem amp_column (h : 1 < E) (b : Bool) (a μ : ℚ) (F : RatMat 2)
    (d : QVec 2) (hd : length₂ (asReal d) = 1) :
    columnOK E (m := m) ⟨a,μ,F,axisBoost E d,none,true⟩ b := by
  have hp : 1 < (E:ℝ) := by exact_mod_cast h
  have ht := Real.log_pos hp
  have he := axis_eq (show 0 < E by linarith) d
  have hx := Real.exp_log (show 0 < (E:ℝ) by linarith)
  exact ⟨_,_,hd,ht,by simpa [chosen] using he,fun _ => hx,boost_col ht he hx⟩

theorem letter_col (E : ℚ) {L : LetterBlock} (h : BlockFor M L) (i : Fin m)
    {e : EdgeSpec m} (he : e ∈ letterEdges i L) (b : Bool) : columnOK E e b := by
  simp only [letterEdges,List.mem_append,List.mem_map,List.mem_singleton] at he
  rcases he with (⟨H,hH,rfl⟩|rfl)|⟨H,hH,rfl⟩
  · exact common_column _ _ _ (h.1 _ (List.mem_append_left _ hH))
  · obtain ⟨α,β,hα,hβ,ha,hb⟩ := h.2.1
    have hh : length₂ ![(1:ℝ),0] = 1 := by simp [length₂,Fin.sum_univ_two]
    have ht : asReal ![(1:ℚ),0] = ![1,0] := by ext j; fin_cases j <;> simp [asReal]
    cases b
    · exact ⟨_,_,hh,hα,ha,by simp,ht⟩
    · exact ⟨_,_,hh,hβ,hb,by simp,ht⟩
  · exact common_column _ _ _ (h.1 _ (List.mem_append_right _ hH))

theorem edge_mem (h : FixedSlots P) (i : Fin n) : P.edge i ∈ halfEdges P := by
  have he := h.2.2.2.2.1
  rw [turn_map] at he
  have hh : P.edge i ∈ halfEdges P ++ halfEdges P :=
    he ▸ List.mem_map_of_mem (turn_all i)
  simpa using hh

theorem setup_cols {b : Fin m → LetterBlock} {G : ℕ}
    (h : ∀ i, BlockFor (A i) (b i)) (he : 1 < E) :
    FixedColumns (setup b G E) := by
  intro s
  let P := setup b G E
  let i := P.vertex s
  change columnOK E (P.edge i) (P.alt s)
  have hh := edge_mem (setup_slots b G E) i
  change P.edge i ∈ half b G E at hh
  rcases List.mem_append.mp hh with hl|ha
  · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hl
    exact letter_col _ (h k) _ hk _
  · generalize P.edge i = e at ha ⊢
    simp [amplificationEdges] at ha
    rcases ha with rfl|rfl|rfl|rfl <;>
      apply amp_column he <;> norm_num [length₂,Fin.sum_univ_two,asReal]

theorem setup_fixed {b : Fin m → LetterBlock} {G : ℕ} (hg : 1 < G) (he : (G:ℚ)^2 < E)
    (h : ∀ i, BlockFor (A i) (b i)) : FixedData A (setup b G E) :=
  ⟨hg,he,h,setup_slots _ _ _,setup_shape _ _ _,setup_cols h (by
    have : 1 < (G:ℚ) := by exact_mod_cast hg
    nlinarith)⟩

theorem exists_data (A : Table m 2) (hd : 0 < D) (he : D < 1)
    (hs : ∀ i, PlanarSpectrum (A i) D) (K : ℕ) :
    ∃ (n h : ℕ) (P : Preset m n h), h ≤ 2*(2*(22*m+4)) ∧ K ≤ P.G ∧
      FixedData A P ∧ Doubles A P.G := by
  choose b hb hL using fun i => block_exists hd he (hs i)
  obtain ⟨hk,hg,hh⟩ := enough _ hb K
  let G := gainSize K b
  let E := (G:ℚ)^2+1
  refine ⟨_,_,setup b G E,?_,hk,setup_fixed hg (by unfold E; linarith) hb,hh⟩
  exact (tag_length _).2.trans (Nat.mul_le_mul_left _ (by
    rw [List.length_append]; have := half_short hL G E; omega))

end PolyCircuit
end OpenLoop
end
