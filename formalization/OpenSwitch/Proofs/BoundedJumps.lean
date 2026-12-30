module

public import OpenSwitch.Proofs.JumpPrice
public import OpenSwitch.Proofs.ConeFull

/-!
Derive preservation and the required jump estimates from a sufficient lower bound on the scale.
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

def Large (P : Preset m n h) (ε : ℚ) (L : ℝ) : Prop :=
  ∀ s j, j ≠ P.vertex s → ¬ NextVertex j (P.vertex s) →
    ∀ X, Lorentz X → L*X 0 ≤ leastValue ((realMat (crossRead P s j ε)).mulVec X)

theorem large_fit (P : Preset m n h) (ha : FixedData A P) (L : ℚ) :
    Large P (fitSize P L) L :=
  let h := fit_bound P L
  fun s j hn hh _ hx => jump_least ha h.1 h.2.1 hn hh (h.2.2 s j) hx

variable {ε : ℚ} {L R : ℝ}

theorem Large.mono (h : Large P ε L) (hr : R ≤ L) : Large P ε R :=
  fun s j hn hh X hx => (mul_le_mul_of_nonneg_right hr (lor_time hx)).trans (h s j hn hh X hx)

theorem Large.preserves (hb : Large P ε L) (ha : FixedData A P) (he : 0 < ε) (hl : 0 ≤ L)
    (s : Fin h) (j : Fin n) (hx : Lorentz X) :
    Lorentz ((realMat (crossRead P s j ε)).mulVec X) := by
  by_cases hn : j = P.vertex s
  · rw [hn,crossRead,stay ha,realMat_one,Matrix.one_mulVec]; exact hx
  by_cases hh : NextVertex j (P.vertex s)
  · obtain ⟨v,θ,γ,hd⟩ := details ha hh
    rw [crossRead,predecessor ha he hh,operation,realMat_smul,hd.mat,Matrix.smul_mulVec]
    exact lor_smul hd.amp.le (boost_lor hd.unit hd.positive hx)
  exact lor_iff.mpr ((mul_nonneg hl (lor_time hx)).trans (hb s j hn hh _ hx))

theorem bounds (ha : FixedData A P) (he : 0 < ε) (hl : 0 < L) (hb : Large P ε L) :
    JumpBounds (circuit P ε) L := by
  refine ⟨fixed_incidence ha.2.2.2.1 rfl rfl rfl,cone_proper ha _,fun s =>
    ⟨stay ha _ s,projection (stay ha _ s),fun _ =>
      cone_into fun j _ => hb.preserves ha he hl.le s j,?_,hb s⟩⟩
  intro j hj
  obtain ⟨v,θ,γ,hd⟩ := details ha hj
  refine ⟨_,_,_,hd.amp,hd.positive,hd.unit,?_⟩
  rw [predecessor ha he hj,operation,realMat_smul,hd.mat]

end PolyCircuit
end OpenLoop
end
