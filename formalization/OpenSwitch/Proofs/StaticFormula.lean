module

public import OpenSwitch.Proofs.ChainFormula

/-!
Encode simplex weights and the blended matrix and prove the equivalence of the resulting
formula.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace ExactReal
open Timed


def mass (a : ℕ) := slot 0 a 0 0
def weighted (a i j : ℕ) := slot 1 a i j
def weights (m : ℕ) (x : ℕ → ℝ) : Vec m := fun a => x (position 0 a 0 0)
def simplexForm (m : ℕ) : FormR :=
  .conj (every fun a : Fin m => .neg (.lt (mass a) (.integer 0)))
    (.eq (total fun a : Fin m => mass a) (.integer 1))

def scales (q : ℚ) (a i j : ℕ) : FormR :=
  .eq (.mul (.integer q.den) (weighted a i j)) (.mul (.integer q.num) (mass a))
def bindTable (L : Table m d) := every fun a => every fun i => every fun j =>
  scales (L a i j) a i j

def blend (m d : ℕ) : ArrayR d := fun i j => total fun a : Fin m => weighted a i j
def staticForm (L : Table m d) : FormR :=
  .conj (simplexForm m) (.conj (bindTable L) (chainForm (blend m d)))

theorem simplex_iff (m : ℕ) (x : ℕ → ℝ) :
    holdsR x (simplexForm m) ↔ Simplex (weights m x) := by
  simp [simplexForm,holdsR,Simplex,weights,mass,valueR,slot]

theorem scales_iff (q : ℚ) (a i j : ℕ) (x : ℕ → ℝ) :
    holdsR x (scales q a i j) ↔ x (position 1 a i j) = x (position 0 a 0 0) * (q:ℝ) := by
  simp only [scales,holdsR,valueR,weighted,mass,slot,Int.cast_natCast,Rat.cast_def]
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [← mul_div_assoc,eq_div_iff hn,mul_comm (q.den:ℝ),mul_comm (q.num:ℝ)]

theorem bind_iff (L : Table m d) (x : ℕ → ℝ) :
    holdsR x (bindTable L) ↔ ∀ (a : Fin m) (i j : Fin d),
      x (position 1 a i j) = x (position 0 a 0 0) * (L a i j : ℝ) := by
  simp only [bindTable,holds_every,scales_iff]

theorem blend_eq (L : Table m d) {x : ℕ → ℝ} (h : holdsR x (bindTable L)) :
    matrixVal x (blend m d) = mix (realize L) (weights m x) := by
  ext i j
  simp only [matrixVal,Matrix.of_apply,blend,val_total,weighted,slot,valueR,(bind_iff L x).mp h]
  simp [mix,realize,realMat,weights,Matrix.sum_apply]

def assignment (L : Table m d) (p : Vec m) (r : ℕ → ℂ) (U : ℕ → CMat d) : ℕ → ℝ :=
  store fun k a i j =>
    match k with
    | 0 => if h : a < m then p ⟨a,h⟩ else 0
    | 1 => if ha : a < m then if hi : i < d then if hj : j < d then
        p ⟨a,ha⟩ * (L ⟨a,ha⟩ ⟨i,hi⟩ ⟨j,hj⟩ : ℝ) else 0 else 0 else 0
    | 2 => (r a).re
    | 3 => (r a).im
    | 4 => if hi : i < d then if hj : j < d then (U a ⟨i,hi⟩ ⟨j,hj⟩).re else 0 else 0
    | _ => if hi : i < d then if hj : j < d then (U a ⟨i,hi⟩ ⟨j,hj⟩).im else 0 else 0

theorem static_iff (L : Table m d) :
    Static (realize L) ↔ ∃ x, holdsR x (staticForm L) := by
  simp only [staticForm,holdsR,simplex_iff,chainForm_iff]
  constructor
  · rintro ⟨B,⟨p,hp,rfl⟩,hh⟩
    obtain ⟨r,U,hu⟩ := (chain_iff _).mp hh
    let x := assignment L p r U
    have hw : weights m x = p := by funext i; simp [weights,x,assignment]
    have hb : holdsR x (bindTable L) := by simp [bind_iff,x,assignment]
    have hr : rootsVal x = r := by funext i; simp [rootsVal,x,assignment]
    have hc : cellsVal d x = U := by
      funext i
      ext j k
      simp [cellsVal,x,assignment]
    refine ⟨x,hw.symm ▸ hp,hb,?_⟩
    rw [blend_eq L hb,hw,hr,hc]
    exact hu
  · rintro ⟨x,hp,hb,hs⟩
    rw [blend_eq L hb] at hs
    exact ⟨_,⟨_,hp,rfl⟩,chain_implies hs⟩

end ExactReal
end OpenLoop
end
