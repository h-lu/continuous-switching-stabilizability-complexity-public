module

public import OpenSwitch.Proofs.CriticalMatrix

/-!
Specialize the critical equation and bound its possible roots using integer coefficients.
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
variable {α : Type} [Fintype α] [DecidableEq α]

def specialize (k : ℕ) : BiPoly →+* IPoly := mapRingHom (evalRingHom (k : ℤ))

theorem evaluated (p : BiPoly) (k : ℕ) (w : ℝ) :
    atReal w (specialize k p) = atPair w k p := by
  change eval₂ (Int.castRingHom ℝ) w (p.map _) = _
  rw [eval₂_map]
  have he : (Int.castRingHom ℝ).comp (evalRingHom (k:ℤ)) = atReal (k:ℝ) := by
    apply RingHom.ext
    intro q
    change (Int.castRingHom ℝ) (eval (k:ℤ) q) = eval₂ (Int.castRingHom ℝ) k q
    rw [← eval₂_at_apply]
    simp
  rw [he]; rfl

theorem specialize_ne {H : BiPoly} (hH : H ≠ 0) {k : ℕ} (h : mass H + 1 ≤ k) :
    specialize k H ≠ 0 := by
  intro he
  have hc : eval (k:ℤ) H.leadingCoeff = 0 := by
    have hm := congrArg (fun p : IPoly => p.coeff H.natDegree) he
    change (H.map (evalRingHom (k:ℤ))).coeff _ = (0:IPoly).coeff _ at hm
    rw [coeff_map,coeff_zero] at hm
    exact hm
  have hb : mass H.leadingCoeff + 1 ≤ k :=
    (Nat.add_le_add_right (mass_coeff H H.natDegree) 1).trans h
  have hh := int_dominate (leadingCoeff_ne_zero.mpr hH) (x := k) (by exact_mod_cast hb)
  have hs : atReal k H.leadingCoeff = 0 := by
    change eval₂ (Int.castRingHom ℝ) k _ = 0
    simp [hc]
  norm_num [hs] at hh

@[simp] theorem specialize_lift (p : IPoly) (k : ℕ) :
    specialize k (p.map C) = p := by
  change (p.map C).map (evalRingHom (k:ℤ)) = p
  rw [Polynomial.map_map,show (evalRingHom (k:ℤ)).comp C = RingHom.id ℤ by exact Subsingleton.elim ..,Polynomial.map_id]

@[simp] theorem specialize_X (k : ℕ) : specialize k (C X) = C (k:ℤ) := by
  change Polynomial.map (evalRingHom (k:ℤ)) (C X) = _
  rw [map_C]; exact congrArg C eval_X

theorem specialized_mass {A : Matrix α α IPoly} (h : ∀ i j, mass (A i j) ≤ n) (k : ℕ) :
    mass (specialize k (equation A).det) ≤ detLimit (Fintype.card α) (k+n) := by
  rw [RingHom.map_det]
  refine mass_det _ (fun i j => ?_)
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,equation,Matrix.sub_apply,map_sub,sub_eq_add_neg]
  refine (Mass.add ..).trans (Nat.add_le_add ?_ ?_)
  · by_cases e : i = j
    · subst j; rw [Matrix.diagonal_apply_eq,specialize_X,mass_C,mass_int,Int.natAbs_natCast]
    · simp [e]
  · rw [Mass.neg,Matrix.map_apply,specialize_lift]
    exact h i j

theorem large_no_root {A : Matrix α α IPoly} (h : ∀ i j, mass (A i j) ≤ n)
    {k : ℕ} (hk : detLimit (Fintype.card α) (1+n) + 1 ≤ k)
    {w : ℝ} (hw : (detLimit (Fintype.card α) (k+n) : ℝ) + 1 ≤ w) :
    atPair w k (equation A).det ≠ 0 := by
  rw [← evaluated]
  have hp := specialize_ne (equation_ne A)
    ((Nat.add_le_add_right (mass_equation h) 1).trans hk)
  have hq := int_dominate hp (le_trans (add_le_add_left
    (Nat.cast_le.mpr (specialized_mass h k)) 1) hw)
  exact abs_pos.mp (zero_lt_one.trans_le hq)

end StrictReal
end OpenLoop
end
