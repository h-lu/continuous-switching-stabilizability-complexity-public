module

public import OpenSwitch.Proofs.Silent
public import OpenSwitch.Proofs.CounterSource
/-! The two exact inverse ratios and their seven-step transfers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Number
open GraphCode GraphCode.Code Relation

abbrev Routine := Code NumberOp

def forward (a : NumberOp) (x y : ℕ) := numberMove a y x
def val (x w : ℕ) := 2^x * 3^w
def U : Routine := atom .twoThirds
def V : Routine := atom .threeQuarters

structure Exact (c : Routine) (x y : ℕ) : Prop where
  unique : ∀ z, Run forward c x z → z = y
  runs : 12 < x → Run forward c x y ∧ 12 < y

variable {c d : Routine} {x w y z n l : ℕ}

theorem Exact.comp (h : Exact c x y) (g : Exact d y z) : Exact (c*d) x z := by
  constructor
  · intro v hv
    obtain ⟨u,hu,he⟩ := run_mul.mp hv
    rw [h.unique u hu] at he
    exact g.unique _ he
  · intro hx
    obtain ⟨hu,hy⟩ := h.runs hx
    obtain ⟨hv,hz⟩ := g.runs hy
    exact ⟨run_mul.mpr ⟨_,hu,hv⟩,hz⟩

theorem Exact.id (x : ℕ) : Exact 1 x x := ⟨fun _ h => (run_one.mp h).symm,fun h => ⟨rfl,h⟩⟩

theorem stepU (x w : ℕ) : Exact U (val (x+1) w) (val x (w+1)) := by
  have ha : val (x+1) w = 2 * val x w := by simp [val,pow_succ]; ring
  have hb : val x (w+1) = 3 * val x w := by simp [val,pow_succ]; ring
  rw [ha,hb]
  constructor
  · intro z hz; change 12 < z ∧ 3 ∣ z ∧ 3*(2*val x w) = 2*z at hz; omega
  · intro h; exact ⟨⟨by omega,dvd_mul_right _ _,by ring⟩,by omega⟩

theorem stepV (x w : ℕ) : Exact V (val x (w+1)) (val (x+2) w) := by
  have ha : val x (w+1) = 3 * val x w := by simp [val,pow_succ]; ring
  have hb : val (x+2) w = 4 * val x w := by simp [val,pow_add]; ring
  rw [ha,hb]
  constructor
  · intro z hz; change 12 < z ∧ 4 ∣ z ∧ 4*(3*val x w) = 3*z at hz; omega
  · intro h; exact ⟨⟨by omega,dvd_mul_right _ _,by ring⟩,by omega⟩

theorem val_no_two (w : ℕ) : ¬2 ∣ val 0 w := by
  simp only [val,pow_zero,one_mul]
  exact fun h => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)

theorem val_no_three (x : ℕ) : ¬3 ∣ val x 0 := by
  simp only [val,pow_zero,mul_one]
  exact fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

theorem noU (w z : ℕ) : ¬ Run forward U (val 0 w) z := by
  intro h
  change 12 < z ∧ 3 ∣ z ∧ 3*val 0 w = 2*z at h
  apply val_no_two w
  omega

theorem noV (x z : ℕ) : ¬ Run forward V (val x 0) z := by
  intro h
  change 12 < z ∧ 4 ∣ z ∧ 4*val x 0 = 3*z at h
  apply val_no_three x
  omega

def left : Routine := (((((U*V)*U)*V)*U)*U)*U
def right : Routine := (((((V*U)*V)*U)*V)*U)*V

theorem stepL (x w : ℕ) : Exact left (val (x+1) w) (val x (w+3)) :=
  ((((((stepU x w).comp (stepV x w)).comp (stepU (x+1) w)).comp
    (stepV (x+1) w)).comp (stepU (x+2) w)).comp (stepU (x+1) (w+1))).comp (stepU x (w+2))

theorem stepR (x w : ℕ) : Exact right (val x (w+1)) (val (x+5) w) :=
  ((((((stepV x w).comp (stepU (x+1) w)).comp (stepV (x+1) w)).comp
    (stepU (x+2) w)).comp (stepV (x+2) w)).comp (stepU (x+3) w)).comp (stepV (x+3) w)

theorem noL (w z : ℕ) : ¬ Run forward left (val 0 w) z := by
  intro h
  simp only [left,run_mul] at h
  obtain ⟨_,⟨_,⟨_,⟨_,⟨_,⟨_,hu,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  exact noU _ _ hu

theorem noR (x z : ℕ) : ¬ Run forward right (val x 0) z := by
  intro h
  simp only [right,run_mul] at h
  obtain ⟨_,⟨_,⟨_,⟨_,⟨_,⟨_,hv,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  exact noV _ _ hv

end Number
end OpenLoop
end
