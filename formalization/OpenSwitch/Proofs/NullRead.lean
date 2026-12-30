module

public import OpenSwitch.Proofs.RootWords
public import OpenSwitch.Proofs.WalkBound

/-!
Analyze the kernel of the readouts using the fixed auxiliary axis slots.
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

variable {v : QVec 2} {ε : ℚ} {x y : Vec 2} {t : ℝ}

abbrev quiet (m : ℕ) (E : ℚ) (v : QVec 2) : EdgeSpec m :=
  ⟨1,1,1,axisBoost E v,none,true⟩

theorem y_slot (hs : FixedSlots P) :
    ∃ s, P.edge (P.vertex s) = quiet m P.E ![0,-1] := by
  have he : quiet m P.E ![0,-1] ∈ (turn n).map P.edge := by
    rw [schedule hs]
    exact List.mem_append_left _ (List.mem_append_right _ (by simp [amplificationEdges,quiet]))
  obtain ⟨i,_,hi⟩ := List.mem_map.mp he
  obtain ⟨s,⟨hv,_⟩,_⟩ := hs.2.2.2.2.2.2 i false (Or.inl rfl)
  exact ⟨s,by rw [hv,hi]⟩

theorem quiet_data (ha : FixedData A P)
    (hq : P.edge (P.vertex s) = quiet m P.E v) :
    ∃ γ, EdgeData (frame P (prev (P.vertex s))) (P.edge (P.vertex s)) (slotBoost P s)
      (P.column (P.vertex s)) (asReal v) (Real.log P.E) γ := by
  obtain ⟨u,θ,γ,hd⟩ := details ha (prev_next (P.vertex s))
  have hm : realMat (axisBoost P.E v) = boost u θ := by
    rw [← hd.mat,slotBoost,hq]; simp
  have hp : 0 < (P.E:ℝ) := by exact_mod_cast (lt_trans zero_lt_one (energy ha))
  have ht : Real.log P.E = θ := by
    have h : Real.cosh (Real.log P.E) = Real.cosh θ := by
      rw [axis_eq (Rat.cast_pos.mp hp)] at hm
      exact congrFun (congrFun hm 0) 0
    exact Real.cosh_injOn (show Real.log (P.E:ℝ) ∈ Ici 0 from
      Real.log_nonneg (by exact_mod_cast (energy ha).le)) hd.positive.le h
  have hu := axis_id hd.positive (by rw [← ht,Real.exp_log hp]) hm
  rw [ht,← hu]
  exact ⟨γ,hd⟩

theorem real_read (p : QVec 2) (O : RatMat 2) (T : Readout)
    (t : ℝ) (x y : Vec 2) :
    (rectReal (read p 1 O T)).mulVec (pack5 t x y) =
      pack t y + (rectReal T).mulVec (x-t • asReal p-(realMat O).mulVec y) := by
  rw [Matrix.mulVec_sub,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
    show rectReal T * realMat O = rectReal (T*O) from (rect_mult T O).symm,rect_mul]
  ext a
  fin_cases a <;> simp [read,pack5,pack,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Fin.sum_univ_five,asReal,rectReal] <;> ring

abbrev lin (b : QVec 2) (x : Vec 2) := asReal b ⬝ᵥ x
abbrev coeff (b : QVec 2) (x : Vec 2) := lin (projRow b) x

theorem coeff_eq (b : QVec 2) (x : Vec 2) :
    coeff b x = ((pairQ b b:ℝ))⁻¹ * lin b x := by
  rw [coeff,projRow,lin,as_smul,smul_dotProduct,Rat.cast_inv]; rfl

theorem correct_real (ε : ℚ) (w b : QVec 2) (l r : QVec 3) (x : Vec 2) :
    (rectReal (correct ε w b l r)).mulVec x =
    coeff w x • asReal l + ((ε:ℝ)⁻¹ * coeff b x) • asReal r := by
  ext i
  simp [correct,rectOuter,rectReal,coeff,lin,asReal,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

abbrev spaceError (P : Preset m n h) (ε : ℚ) (i : Fin n) (t : ℝ) (x y : Vec 2) :=
  x - t • asReal (P.p i) - (realMat ((layout P ε).offset i)).mulVec y

theorem null_quiet (ha : FixedData A P)
    (hq : P.edge (P.vertex s) = quiet m P.E v)
    (hz : (rectReal ((circuit P ε).V s)).mulVec (pack5 t x y) = 0) :
    ∃ γ : ℝ, 0 < γ ∧
      let i := P.vertex s
      let z := spaceError P ε i t x y
      let c := Real.cosh (Real.log P.E)-1
      let u := Real.sinh (Real.log P.E)
      let a := coeff (chord P i) z
      let b := (ε:ℝ)⁻¹ * coeff (P.b i) z * γ⁻¹
      t+c*a+u*b = 0 ∧ ∀ k, y k + (v k:ℝ)*(u*a+c*b) = 0 := by
  obtain ⟨γ,hd⟩ := quiet_data ha hq
  have hf : (frame P (P.vertex s))⁻¹ = 1 := by rw [frame,hq]; exact inv_one
  change (rectReal (read (P.p _) (frame P (P.vertex s))⁻¹ _ ((layout P ε).correction s))).mulVec _ = 0 at hz
  rw [hf,real_read] at hz
  have h₁ : asReal (tang P s) = _ := hd.along_eq
  have h₂ : asReal (deep P s) = _ := hd.inward_eq
  have hq₀ : (P.edge (P.vertex s)).a = 1 := by rw [hq]
  have hq₁ : (P.edge (P.vertex s)).μ = 1 := by rw [hq]
  rw [hq₀] at h₁
  rw [hq₀,hq₁] at h₂
  change pack t y + (rectReal (correct ε (chord P (P.vertex s)) (P.b (P.vertex s))
    (tang P s) (deep P s))).mulVec (spaceError P ε (P.vertex s) t x y) = _ at hz
  rw [correct_real,h₁,h₂] at hz
  refine ⟨γ,hd.scale,?_,?_⟩
  · have h := congrFun hz 0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
    simp only [pack,Matrix.cons_val_zero,Fin.cons_zero,Pi.zero_apply,Rat.cast_one,one_mul] at h
    linarith only [h]
  · intro k
    have h := congrFun hz k.succ
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.cons_succ] at h
    have hk : pack t y k.succ = y k := by fin_cases k <;> rfl
    rw [hk] at h
    simp only [asReal,Pi.zero_apply,Rat.cast_one,one_mul] at h
    linarith only [h]

end PolyCircuit
end OpenLoop
end
