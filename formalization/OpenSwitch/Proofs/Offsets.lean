module

public import OpenSwitch.Proofs.Correction

/-!
Choose offsets with prescribed consecutive differences and prove the supporting inequalities.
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

def delta (P : Preset m n h) (i : Fin n) := outer (P.b i) (P.column i)
def accum (P : Preset m n h) (i : Fin n) : RatMat 2 :=
  ∑ j : Fin n, if j.val ≤ i.val then delta P j else 0

def drift (P : Preset m n h) (i : Fin n) := delta P (P.vertex P.root)-accum P i

theorem delta_total (hs : FixedSlots P) (hp : FixedPolygon P) :
    ∑ i, delta P i = 0 := by
  obtain ⟨_,⟨_,hh⟩,_⟩ := hp
  have ht (i : Fin n) : delta P (opposite hs.2.1 i) = -delta P i := by
    obtain ⟨_,hb,hc⟩ := hh i (opp i) rfl
    change outer (P.b (opp i)) (P.column (opp i)) = -outer _ _
    rw [hb,hc]; ext; simp [outer]
  have he := Equiv.sum_comp (opposite hs.2.1) (delta P)
  simp only [ht,Finset.sum_neg_distrib] at he
  ext i j
  have hh' := congrFun (congrFun he i) j
  rw [Matrix.neg_apply] at hh'
  rw [Matrix.zero_apply]
  linarith

theorem accum_start (hi : i.val=0) : accum P i = delta P i := by
  unfold accum
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Fin.ext (by omega)))]
  · simp

theorem drift_zero (hs : FixedSlots P) : drift P (P.vertex P.root) = 0 := by
  rw [drift,accum_start hs.2.2.1,sub_self]

theorem drift_step (hs : FixedSlots P) (hp : FixedPolygon P) (he : NextVertex j i) :
    drift P j-drift P i = delta P i := by
  rw [drift,drift,sub_sub_sub_cancel_left]
  rcases next_cases he with hh|⟨hi,hj⟩
  · rw [accum,accum,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp [hh]
    · intro k _ hk
      have hne : k.val ≠ i.val := fun h => hk (Fin.ext h)
      split_ifs <;> first | exact sub_self _ | omega
    · simp
  · have hz : accum P j = 0 := by
      have ht (k : Fin n) : k.val ≤ j.val := by omega
      simp [accum,ht,delta_total hs hp]
    rw [accum_start hi,hz,sub_zero]

abbrev chord (P : Preset m n h) (i : Fin n) := P.p (prev i)-P.p i
abbrev tang (P : Preset m n h) (s : Fin h) := along (factor P s) (slotBoost P s)
abbrev deep (P : Preset m n h) (s : Fin h) :=
  let i := P.vertex s
  inward (factor P s) (P.edge i).μ (slotBoost P s)
    (Matrix.vecMul (P.column i) (frame P (prev i)))

def layout (P : Preset m n h) (ε : ℚ) : Layout n h :=
  ⟨P.p,P.b,P.column,frame P,fun i => ε • drift P i,
    fun s => correct ε (chord P (P.vertex s)) (P.b (P.vertex s)) (tang P s) (deep P s),ε⟩

theorem offset_zero (hs : FixedSlots P) (ε : ℚ) :
    (layout P ε).offset (P.vertex P.root) = 0 := by simp [layout,drift_zero hs]

theorem offset_step (ha : FixedData A P) (ε : ℚ) (he : NextVertex j i) :
    (layout P ε).offset j - (layout P ε).offset i = ε • outer (P.b i) (P.column i) := by
  simp only [layout,← smul_sub,drift_step ha.2.2.2.1 ha.2.2.2.2.1 he]
  rfl

theorem geometry (ha : FixedData A P) (i : Fin n) :
    chord P i ≠ 0 ∧ P.b i ≠ 0 ∧ pairQ (P.b i) (chord P i) = 0 := by
  have hs := ha.2.2.2.1
  obtain ⟨hi,_,_,hp⟩ := ha.2.2.2.2.1
  obtain ⟨he,ht⟩ := hp _ _ (prev_next i)
  have hn : 1 < n := by have := hs.1; omega
  refine ⟨sub_ne_zero.mpr (hi.ne (next_ne hn (prev_next i))),?_,he⟩
  intro hb
  have hg := next_iff.mpr (rfl : go i 1 = go i 1)
  have hh : go i 1 ≠ prev i := fun h => next_irrev hs.1 hg (by rw [h]; exact prev_next i)
  have := ht _ (next_ne hn hg).symm hh
  simp [hb,pairQ] at this

theorem prescribed (ha : FixedData A P) {ε : ℚ} (he : 0 < ε) :
    PrescribedRead P (layout P ε) := by
  intro s j hj
  obtain ⟨v,θ,γ,hd⟩ := details ha hj
  obtain ⟨hw,hb,ht⟩ := geometry ha (P.vertex s)
  refine ⟨v,θ,γ,hd.unit,hd.positive,hd.scale,hd.amp,hd.mat,hd.low,hd.high,
    hd.axes,hd.direction,?_,?_⟩
  · rw [← next_prev hj]
    simp only [layout,correct_w (w := chord P (P.vertex s)) _ _ _ hw ht]
    exact hd.along_eq
  · have h' := correct_b (tang P s) (deep P s) he hb ht
    have hr := congrArg asReal h'
    have hc (x : QVec 3) : asReal (ε • x) = (ε:ℝ) • asReal x := by ext; simp [asReal]
    rw [hc] at hr
    refine hr.trans ?_
    dsimp only [deep]
    rw [next_prev hj]; exact hd.inward_eq

theorem normal_interior (ha : FixedData A P) (s : Fin h) :
    0 < leastValue (asReal (deep P s)) := by
  obtain ⟨_,_,_,hd⟩ := details ha (prev_next (P.vertex s))
  exact hd.interior

end PolyCircuit
end OpenLoop
end
