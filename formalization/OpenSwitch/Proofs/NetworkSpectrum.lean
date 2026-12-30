module

public import OpenSwitch.Proofs.CycleEquation

/-!
Solve the shifted spectral equation and characterize static stability by the strict polynomial
test.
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


theorem eig_offset (A : Mat d) (z : ℂ) : z ∈ eig (A-1) ↔ z+1 ∈ eig A := by
  simp only [eig_iff,map_sub,map_one,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_iff_eq_add,
    add_smul,one_smul]

variable {P : SumR ℕ} {p : Vec m} {z : ℂ}

theorem routes_eq (P : SumR ℕ) (p : Vec m) :
    (∑ q : Route m, (((coeff P q):ℝ):ℂ) * ∏ j, (p (q j):ℂ)) = (total P p : ℂ) := by
  simp [total,mon]

theorem route_spectrum (hp : Simplex p) (hz : z+1 ≠ 0) :
    z ∈ eig (mix (realize (network m P)) p) ↔ (z+1)^12 = (total P p : ℂ) := by
  rw [network_mix P hp,eig_offset,vector_iff,← routes_eq]
  exact ⟨fun ⟨_,hx,h⟩ => scalar_eq hx hz h,scalar_vec (m:=m)
    (c:=fun q => ((coeff P q:ℝ):ℂ)) (p:=fun j => (p j:ℂ)) hz⟩

theorem total_nonneg (P : SumR ℕ) (hp : Simplex p) : 0 ≤ total P p :=
  Finset.sum_nonneg fun q _ => mul_nonneg
    (by exact_mod_cast (coeff_pos P q).le) (Finset.prod_nonneg fun _ _ => hp.1 _)

theorem stable_network (P : SumR ℕ) (hp : Simplex p) :
    Hurwitz (mix (realize (network m P)) p) ↔ total P p < 1 := by
  constructor
  · intro hs
    by_contra! h
    let t := total P p ^ ((12:ℕ):ℝ)⁻¹
    have ht : 1 ≤ t := Real.one_le_rpow h (by positivity)
    have he : t ^ 12 = total P p := Real.rpow_inv_natCast_pow (total_nonneg P hp) (by decide)
    have hz : (t:ℂ)-1+1 ≠ 0 := by simpa using (show t ≠ 0 by linarith)
    have hh := hs _ ((route_spectrum hp hz (P:=P)).mpr (by
      rw [sub_add_cancel,← Complex.ofReal_pow,he]))
    simp at hh
    linarith
  · intro hs z hz
    by_contra! h
    have ht : 1 ≤ ‖z+1‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      simp [h]
    have hn : z+1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ht)
    have he := congrArg norm ((route_spectrum hp hn).mp hz)
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (total_nonneg P hp)] at he
    exact hs.not_ge (he ▸ one_le_pow₀ ht)

theorem network_iff (h : Low 10 P) :
    Static (realize (network (slots P) P)) ↔ ∃ x, val P x < 0 := by
  rw [← total_iff h]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,hh⟩
    exact ⟨p,hp,(stable_network _ hp).mp hh⟩
  · rintro ⟨p,hp,hh⟩
    exact ⟨_,⟨p,hp,rfl⟩,(stable_network _ hp).mpr hh⟩

end StrictReal
end OpenLoop
end
