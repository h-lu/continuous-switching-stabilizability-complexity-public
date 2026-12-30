module

public import OpenSwitch.Proofs.SignedSimplex
public import OpenSwitch.Proofs.Spectral

/-!
Construct rational Metzler modes with diagonal minus one from weighted cycles sharing a hub.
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


abbrev Route (m : ℕ) := Fin 11 → Fin m
abbrev Hub (m : ℕ) := Option (Route m × Fin 11)
def order (m : ℕ) := m^11 * 11 + 1

def index (m : ℕ) : Fin (order m) ≃ Hub m :=
  (finSuccEquiv _).trans ((finProdFinEquiv.symm.trans
    (finFunctionFinEquiv.symm.prodCongr (Equiv.refl _))).optionCongr)

variable {R : Type} [CommRing R]
def edge (c : Route m → R) (p : Fin m → R) : Hub m → Hub m → R
  | none,none => 0
  | none,some (q,j) => if j.val = 10 then p (q j) else 0
  | some (q,k),none => if k.val = 0 then c q else 0
  | some (q,k),some (b,j) => if q = b ∧ k.val = j.val+1 then p (b j) else 0

def mat (c : Route m → R) (p : Fin m → R) : Matrix (Fin (order m)) (Fin (order m)) R :=
  Matrix.of fun i j => edge c p (index m i) (index m j)

def pulse (a i : Fin m) : ℚ := if i = a then 1 else 0

def network (m : ℕ) (P : SumR ℕ) : Table m (order m) :=
  fun a => mat (coeff P) (pulse a) - 1

theorem edge_diag (c : Route m → R) (p : Fin m → R) (i : Hub m) : edge c p i i = 0 := by
  rcases i with _|⟨q,k⟩ <;> simp [edge]

theorem network_metzler (P : SumR ℕ) : MetzlerMinusOne m (order m) (network m P) := by
  intro i
  constructor
  · intro a b hab
    change 0 ≤ ((network m P i a b : ℚ) : ℝ)
    simp only [network,Matrix.sub_apply,Matrix.one_apply_ne hab,sub_zero,mat,Matrix.of_apply]
    have he (x y : Hub m) : 0 ≤ edge (coeff P) (pulse i) x y := by
      rcases x with _|⟨q,k⟩ <;> rcases y with _|⟨b,j⟩ <;> simp only [edge,pulse] <;>
        (try split_ifs) <;> first | exact (coeff_pos ..).le | norm_num
    exact_mod_cast he (index m a) (index m b)
  · intro j
    simp [network,mat,edge_diag]

theorem mixed_edge (P : SumR ℕ) {p : Vec m} (hp : Simplex p) (x y : Hub m) :
    (∑ i, p i * ((edge (coeff P) (pulse i) x y : ℚ) : ℝ)) =
      edge (fun q => (coeff P q:ℝ)) p x y := by
  have hc (b : Prop) [Decidable b] : ((if b then 1 else 0 : ℚ):ℝ) = if b then 1 else 0 :=
    by split <;> simp
  rcases x with _|⟨q,k⟩ <;> rcases y with _|⟨b,j⟩ <;> simp only [edge] <;>
    (try split_ifs) <;> simp [pulse,hc,mul_ite,← Finset.sum_mul,hp.2]

theorem network_mix (P : SumR ℕ) {p : Vec m} (hp : Simplex p) :
    mix (realize (network m P)) p = mat (fun q => (coeff P q:ℝ)) p - 1 := by
  ext i j
  simp only [mix,Matrix.sum_apply,realize,realMat,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    network,Matrix.sub_apply,mat,Matrix.of_apply,Rat.cast_sub,mul_sub,Finset.sum_sub_distrib,
    mixed_edge P hp,← Finset.sum_mul,hp.2,one_mul]
  by_cases e : i = j <;> simp [Matrix.one_apply,e]

end StrictReal
end OpenLoop
end
