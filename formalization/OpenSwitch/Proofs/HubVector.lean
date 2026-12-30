module

public import OpenSwitch.Proofs.ReturnNetwork

/-!
Write the eigenvector equations at the common vertex and along each private route.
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


def action (c : Route m → ℂ) (p : Fin m → ℂ) (x : Hub m → ℂ) (i : Hub m) :=
  ∑ j, edge c p i j * x j

variable (c : Route m → ℂ) (p : Fin m → ℂ) (x : Hub m → ℂ)

theorem center_action :
    action c p x none = ∑ q : Route m, p (q (Fin.last 10)) * x (some (q,Fin.last 10)) := by
  rw [action,Fintype.sum_option,Fintype.sum_prod_type]
  have he (j : Fin 11) : j.val = 10 ↔ j = Fin.last 10 := ⟨fun e => Fin.ext e,by rintro rfl;rfl⟩
  simp [edge,he,ite_mul]

theorem begin_action (q : Route m) :
    action c p x (some (q,0)) = c q * x none := by
  rw [action,Fintype.sum_option,Fintype.sum_prod_type]
  simp [edge]

theorem more_action (q : Route m) (i : Fin 10) :
    action c p x (some (q,i.succ)) = p (q i.castSucc) * x (some (q,i.castSucc)) := by
  rw [action,Fintype.sum_option]
  have he (j : Fin 11) : i.val = j.val ↔ j = i.castSucc :=
    ⟨fun e => Fin.ext e.symm,by rintro rfl; rfl⟩
  simp only [edge,Fin.val_succ,Nat.succ_ne_zero,ite_false,zero_mul,zero_add,Nat.add_right_cancel_iff]
  rw [Finset.sum_eq_single (q,i.castSucc)]
  · simp
  · rintro ⟨b,j⟩ _ h
    have : ¬ (q = b ∧ i.val = j.val) := by
      rintro ⟨rfl,hj⟩; exact h (Prod.ext rfl ((he j).mp hj))
    simp [this]
  · simp

theorem vector_iff {a : Route m → ℝ} {v : Vec m} {z : ℂ} :
    z ∈ eig (mat a v) ↔
      ∃ y : Hub m → ℂ, y ≠ 0 ∧
        ∀ i, action (fun q => a q) (fun j => v j) y i = z * y i := by
  have he (x : Hub m → ℂ) (i : Fin (order m)) :
      (complexify (mat a v)).mulVec (x ∘ index m) i =
        action (fun q => a q) (fun j => v j) x (index m i) := by
    have hc (u w : Hub m) :
        ((edge a v u w : ℝ) : ℂ) = edge (fun q => (a q:ℂ)) (fun j => (v j:ℂ)) u w := by
      rcases u with _|⟨q,k⟩ <;> rcases w with _|⟨b,j⟩ <;> simp only [edge] <;>
        (try split_ifs) <;> simp
    rw [action,← (index m).sum_comp]
    simp [complexify,mat,Matrix.mulVec,dotProduct,hc]
  rw [eig_iff]
  constructor
  · rintro ⟨y,hy,hh⟩
    refine ⟨y ∘ (index m).symm,fun h => hy (funext fun i => ?_),fun i => ?_⟩
    · simpa using congrFun h (index m i)
    · have eq := he (y ∘ (index m).symm) ((index m).symm i)
      rw [show (y ∘ (index m).symm) ∘ index m = y from funext fun j => by simp,
        Equiv.apply_symm_apply,hh] at eq
      exact eq.symm
  · rintro ⟨y,hy,hh⟩
    refine ⟨y ∘ index m,fun h => hy (funext fun i => ?_),funext fun i => ?_⟩
    · simpa using congrFun h ((index m).symm i)
    · exact (he y i).trans (hh _)

end StrictReal
end OpenLoop
end
