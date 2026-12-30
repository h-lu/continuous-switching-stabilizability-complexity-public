module

public import OpenSwitch.Proofs.ResidueLoops
/-! Five arithmetic operations at machine instruction boundaries. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Number
open GraphCode GraphCode.Code Relation


variable {c d : Routine} {x w y z n l p q a b : ℕ}

open Counter (Store)
def base (i : Fin 2) : ℕ := if i = 0 then 2 else 3

def load (v : Store) (j : ℕ) := 2^(v 0) * 3^(v 1) * 55^j
def encodeState (v : Store) (j : ℕ) := val (14 * load v j) 0

theorem large (v : Store) (j : ℕ) : 12 < encodeState v j := by
  have hp : 0 < load v j := by unfold load; positivity
  have he : 2^14 ≤ (2:ℕ)^(14 * load v j) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  simp only [encodeState,val,pow_zero,mul_one]
  exact lt_of_lt_of_le (by decide) he

theorem base_prime (i : Fin 2) : (base i).Prime := by fin_cases i <;> decide

theorem load_inc (v : Store) (j : ℕ) (i : Fin 2) :
    load (Function.update v i (v i+1)) j = base i * load v j := by
  fin_cases i <;> simp [base,load,pow_succ] <;> ring

theorem load_dec {v : Store} (j : ℕ) {i : Fin 2} (h : v i ≠ 0) :
    load v j = base i * load (Function.update v i (v i-1)) j := by
  rw [← load_inc,Function.update_self,Function.update_idem,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero h),Function.update_eq_self]

theorem load_next (v : Store) (j : ℕ) : load v (j+1) = 55 * load v j := by
  unfold load; rw [pow_succ]; ring

theorem load_ne {v : Store} {i : Fin 2} (h : v i = 0) (j : ℕ) : ¬ base i ∣ load v j := by
  intro hd
  rcases (base_prime i).dvd_mul.mp hd with he|he
  · fin_cases i
    · change v 0 = 0 at h
      simp [h] at he
      exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow he)
    · change v 1 = 0 at h
      simp [h] at he
      exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow he)
  · have := (base_prime i).dvd_of_dvd_pow he
    revert this; fin_cases i <;> decide

theorem load_dvd (v : Store) (i : Fin 2) (j : ℕ) : base i ∣ load v j ↔ v i ≠ 0 := by
  exact ⟨fun h hz => load_ne hz j h,fun h => ⟨_,load_dec j h⟩⟩

def inc (i : Fin 2) : Routine := finish (star (group 1 (if i = 0 then 19 else 30)))
def dec (i : Fin 2) : Routine := finish (star (group (base i) (if i = 0 then 5 else 2)))
def checkZero (i : Fin 2) : Routine := finish (unaligned (group 1 8) (base i))

variable (i : Fin 2) (v : Store) (j : ℕ)

theorem run_inc : Run forward (inc i) (encodeState v j) z ↔
    z = encodeState (Function.update v i (v i + 1)) (j+1) := by
  rw [inc,encodeState,finish_run (whole_group _ _ (by decide)).any (large v j)]
  simp only [true_and,mul_one,Nat.mul_right_inj (by decide : (14:ℕ) ≠ 0),exists_eq_left',
    encodeState,load_next,load_inc]
  fin_cases i <;> norm_num [base] <;> ring_nf

theorem run_dec : Run forward (dec i) (encodeState v j) z ↔
    v i ≠ 0 ∧ z = encodeState (Function.update v i (v i - 1)) (j+1) := by
  rw [dec,encodeState,finish_run (whole_group _ _ (base_prime i).pos).any (large v j)]
  simp only [true_and, mul_assoc 14, Nat.mul_right_inj (by decide : (14:ℕ) ≠ 0)]
  constructor
  · rintro ⟨n,he,rfl⟩
    have hv := (load_dvd v i j).mp (dvd_of_mul_right_eq _ he.symm)
    have hn := mul_left_cancel₀ (base_prime i).ne_zero (he.symm.trans (load_dec j hv))
    refine ⟨hv,?_⟩
    rw [hn,encodeState,load_next]
    fin_cases i <;> norm_num [base] <;> ring_nf
  · rintro ⟨hv,rfl⟩
    refine ⟨_,load_dec j hv,?_⟩
    rw [encodeState,load_next]
    fin_cases i <;> norm_num [base] <;> ring_nf

theorem run_check : Run forward (checkZero i) (encodeState v j) z ↔
    v i = 0 ∧ z = encodeState v (j+1) := by
  rw [checkZero,encodeState,
    finish_run ((whole_group _ _ (by decide)).unaligned _ (base_prime i).pos) (large v j)]
  simp only [mul_one,Nat.mul_right_inj (by decide : (14:ℕ) ≠ 0),show ∀ (n : ℕ) (P : Prop), (¬base i ∣ n) ∧ load v j = n ∧ P ↔ load v j = n ∧ (¬base i ∣ n) ∧ P from fun _ _ => and_left_comm,
    exists_eq_left',load_dvd,
    not_ne_iff,encodeState,load_next]
  ring_nf

end Number
end OpenLoop
end
