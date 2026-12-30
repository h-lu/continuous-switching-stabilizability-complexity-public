module

public import OpenSwitch.Proofs.Critical
/-! Commutation and spectral normalization in the common lift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

@[simp] theorem real_outer (u f : QVec d) :
    realMat (outer u f) = outer (asReal u) (asReal f) := by
  ext; simp [realMat,outer,asReal]

namespace Lift

def extModes (A : Family m d) (a : ℕ) : Family m (d+1) := fun i => auxiliary (a:ℝ) (A i)
def modes (L : Table m d) (a : ℕ) : Table m (d+1) :=
  fun i => physical (auxiliary (a:ℚ) (L i))
def reset (η : ℚ) (v f : QVec d) :=
  physical (outer (liftedVector η v) (liftedVector η f) - 1)

variable {L : Table m d} {v f : QVec d} {a : ℕ} {η : ℚ}

theorem modes_eq (L : Table m d) (a : ℕ) (i : Fin m) :
    realize (modes L a) i = S d * extModes (realize L) a i * T d := by
  simp [realize,modes,physical_eq,realMat_auxiliary,extModes]

theorem reset_eq (η : ℚ) (v f : QVec d) :
    realMat (reset η v f) = S d * back 1 (asReal (liftedVector η v))
      (asReal (liftedVector η f)) * T d := by
  simp [reset,physical_eq,back]

theorem lift_eq (L : Table m d) (a : ℕ) (η : ℚ) (v f : QVec d) (i : Fin (m+1)) :
    realize (liftTable L a η v f) i =
      S d * appendMode (extModes (realize L) a)
        (back 1 (asReal (liftedVector η v)) (asReal (liftedVector η f))) i * T d := by
  change realize (appendMode (modes L a) (reset η v f)) i = _
  cases i using Fin.lastCases <;> simp [realize_append,modes_eq,reset_eq]

theorem ext_commuting {A : Family m d} (hc : Commuting A) (a : ℕ) :
    Commuting (extModes A a) := by
  intro i j
  have he : (A i - (a:ℝ) • 1) * (A j - (a:ℝ) • 1) =
      (A j - (a:ℝ) • 1) * (A i - (a:ℝ) • 1) := by
    simp only [mul_sub,sub_mul,smul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,hc i j]
    abel
  apply Matrix.mulVec_injective
  funext x
  rw [← Fin.cons_self_tail x]
  simp only [extModes,← Matrix.mulVec_mulVec,aux_act]
  rw [Matrix.mulVec_mulVec,he,Matrix.mulVec_mulVec]

theorem modes_commuting (hc : Commuting (realize L)) (a : ℕ) :
    Commuting (realize (modes L a)) := by
  intro i j
  rw [modes_eq,modes_eq,(pair d).mul,(pair d).mul,ext_commuting hc a i j]

theorem normalized (h : pairQ f v = 0) (η : ℚ) :
    gain (asReal (liftedVector η f)) 1 (asReal (liftedVector η v)) = 1 := by
  have he : asReal f ⬝ᵥ asReal v = 0 := by
    simpa [asReal,dotProduct,pairQ] using congrArg (fun a : ℚ => (a:ℝ)) h
  rw [gain_one,real_lift,real_lift,dotProduct,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,one_mul]
  change 1 + ((η:ℝ) • asReal f) ⬝ᵥ ((η:ℝ) • asReal v) = 1
  rw [smul_dotProduct,dotProduct_smul,he,smul_zero,smul_zero,add_zero]

theorem critical (hL : ∀ i, ∀ z ∈ eig (realize L i), z.re = 0) (hf : pairQ f v = 0)
    (h : PositiveLift L a η v f) : CriticalMetzler (realize (liftTable L a η v f)) := by
  intro i
  refine ⟨h.2.2.1 i,?_⟩
  rw [lift_eq,(pair d).abscissa_eq]
  cases i using Fin.lastCases with
  | last => rw [append_last]; exact back_critical (normalized hf η)
  | cast i => rw [append_cast]; exact aux_critical (Nat.cast_nonneg a) (hL i)

theorem legal_lift {D : Family m d} {w : Word d} {c : Timing} (h : Legal D .listed c w) (a : ℕ) :
    Legal (extModes D a) .listed c (liftWord a w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨ht,i,hi⟩ := h q hq
  exact ⟨ht,i,congrArg (auxiliary (a:ℝ)) hi⟩

theorem unlift {D : Family m d} {w : Word (d+1)} (h : Legal (extModes D a) .listed .free w) :
    ∃ z, Legal D .listed .free z ∧ w = liftWord a z := by
  induction w with
  | nil => exact ⟨[],legal_nil,rfl⟩
  | cons p w ih =>
    obtain ⟨⟨ht,i,hi⟩,hw⟩ := legal_cons.mp h
    obtain ⟨z,hz,rfl⟩ := ih hw
    refine ⟨(p.1,D i)::z,legal_cons.mpr ⟨⟨ht,i,rfl⟩,hz⟩,?_⟩
    change p :: liftWord a z = (p.1,extModes D a i) :: liftWord a z
    rw [← hi]

@[simp] theorem elapsed_lift (w : Word d) (a : ℕ) : elapsed (liftWord a w) = elapsed w := by
  induction w <;> simp_all [liftWord]

end Lift
end OpenLoop
end
