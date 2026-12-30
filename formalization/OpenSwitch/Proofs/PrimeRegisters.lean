module

public import OpenSwitch.Proofs.Counter
public import Mathlib.NumberTheory.PrimeCounting
/-! A register file as the prime factorization of one positive counter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Counter
variable {k : ℕ}

def primeAt (i : Fin k) : ℕ := Nat.nth Nat.Prime i.val
def pack (v : Fin k → ℕ) := ∏ i, primeAt i ^ v i

theorem prime (i : Fin k) : (primeAt i).Prime := Nat.prime_nth_prime _

theorem unique_prime {i j : Fin k} (he : primeAt i = primeAt j) : i = j :=
  Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he)

theorem pack_inc (v : Fin k → ℕ) (i : Fin k) :
    pack (Function.update v i (v i + 1)) = primeAt i * pack v := by
  unfold pack
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => primeAt j ^ v j) (Finset.mem_univ i),
    Function.update_self,pow_succ,mul_comm _ (primeAt i),mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem pack_dec {v : Fin k → ℕ} {i : Fin k} (h : v i ≠ 0) :
    pack v = primeAt i * pack (Function.update v i (v i - 1)) := by
  rw [← pack_inc,Function.update_self,Function.update_idem,Nat.sub_add_cancel (Nat.pos_of_ne_zero h),
    Function.update_eq_self]

theorem pack_zero {v : Fin k → ℕ} {i : Fin k} (h : v i = 0) :
    ¬ primeAt i ∣ pack v := by
  intro he
  obtain ⟨j,_,hj⟩ := (prime i).prime.exists_mem_finset_dvd he
  have hij := unique_prime ((Nat.prime_dvd_prime_iff_eq (prime i) (prime j)).mp
    ((prime i).dvd_of_dvd_pow hj))
  subst j
  rw [h,pow_zero] at hj
  exact (prime i).not_dvd_one hj

open Hilbert10.RegisterMachine in
theorem pack_start (k e : ℕ) : pack (unaryConfig k e) = 2^e := by
  rw [pack,Finset.prod_eq_single 0]
  · simp [unaryConfig,primeAt,Nat.nth_prime_zero_eq_two]
  · intro i _ hi; simp [unaryConfig,hi]
  · simp

theorem register_source :
    ∃ (k : ℕ) (P : Hilbert10.RegisterMachine.Program (k+1)), ∀ e,
      Halt e ↔ Hilbert10.RegisterMachine.Halts P ⟨0,Hilbert10.RegisterMachine.unaryConfig k e⟩ := by
  have h := Partrec.map halt_complete.1 (Computable.const (0:ℕ)).to₂
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h)
  obtain ⟨k,P,hP⟩ := Hilbert10.RegisterMachine.exists_cleanMachine c
  refine ⟨k,P,fun e => ?_⟩
  rw [hP.halts_iff,hc]
  simp [Part.assert]

end Counter
end OpenLoop
end
