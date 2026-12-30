module

public import OpenSwitch.Proofs.Microcode
/-! Each run of transfer instructions, including a nonempty pending block. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Counter
variable {k : ℕ}

open Hilbert10.RegisterMachine (Instr)
variable (P : List (Instr k)) (i : Fin k) (p z : Fin (P.length+1))

theorem factor_le (i : Fin k) (b : Bool) : factor i b ≤ cap k := by
  cases b
  · exact prime_le i
  · exact one_le i

theorem fill (b : Bool) (a r n : ℕ) (hn : n ≤ cap k) :
    Runs P (cfg (.restore i b p (clip (cap k) n)) a r) (cfg (.restore i b p 0) (a+n) r) := by
  induction n generalizing a with
  | zero => exact .refl _ _
  | succ n ih =>
    have hh := ih (a+1) (by omega)
    rw [show a + (n+1) = a+1+n by omega]
    apply Runs.step _ hh
    rw [tick_cfg]
    simp [codeFor,clip_val hn,execute,cfg]

theorem restore (b : Bool) (a r : ℕ) :
    Runs P (cfg (.restore i b p 0) a r) (cfg (.main p) (a+factor i b*r) 0) := by
  induction r generalizing a with
  | zero =>
    apply Runs.one
    rw [tick_cfg]
    simp [codeFor,execute,cfg]
  | succ r ih =>
    have hh := (fill P i p b a r _ (factor_le i b)).trans (ih (a+factor i b))
    rw [show a+factor i b*(r+1) = a+factor i b+factor i b*r by ring]
    apply Runs.step _ hh
    rw [tick_cfg]
    simp [codeFor,execute,cfg]

theorem supply (a r n : ℕ) (hn : n ≤ cap k) :
    Runs P (cfg (.mult i p (clip (cap k) n)) a r) (cfg (.mult i p 0) a (r+n)) := by
  induction n generalizing r with
  | zero => exact .refl _ _
  | succ n ih =>
    have hh := ih (r+1) (by omega)
    rw [show r + (n+1) = r+1+n by omega]
    apply Runs.step _ hh
    rw [tick_cfg]
    simp [codeFor,clip_val hn,execute,cfg]

theorem multiply (a r : ℕ) :
    Runs P (cfg (.mult i p 0) a r) (cfg (.main p) (r+primeAt i*a) 0) := by
  induction a generalizing r with
  | zero =>
    have hh := restore P i p true 0 r
    simp only [factor,ite_true,one_mul,zero_add] at hh
    rw [mul_zero,add_zero]
    apply Runs.step _ hh
    rw [tick_cfg]
    simp [codeFor,execute,cfg]
  | succ a ih =>
    have hh := (supply P i p a r _ (prime_le i)).trans (ih (r+primeAt i))
    rw [show r+primeAt i*(a+1) = r+primeAt i+primeAt i*a by ring]
    apply Runs.step _ hh
    rw [tick_cfg]
    simp [codeFor,execute,cfg]

theorem take_block (a r n j : ℕ) (hn : j+n ≤ primeAt i) :
    Runs P (cfg (.divide i p z (clip (cap k) j)) (a+n) r)
      (cfg (.divide i p z (clip (cap k) (j+n))) a r) := by
  induction n generalizing j with
  | zero => exact .refl _ _
  | succ n ih =>
    have hj : j ≤ cap k := by have := prime_le i; omega
    have hh := ih (j+1) (by omega)
    rw [show j+(n+1) = j+1+n by omega]
    apply Runs.step _ hh
    rw [tick_cfg]
    simp [codeFor,clip_val hj,show j ≠ primeAt i by omega,execute,cfg]

theorem full_blocks (a r n : ℕ) :
    Runs P (cfg (.divide i p z 0) (a+primeAt i*n) r)
      (cfg (.divide i p z 0) a (r+n)) := by
  induction n generalizing r with
  | zero => simpa using Runs.refl P (cfg (.divide i p z 0) a r)
  | succ n ih =>
    have h := take_block P i p z (a+primeAt i*n) r (primeAt i) 0 (by simp)
    rw [show a+primeAt i*(n+1) = a+primeAt i*n+primeAt i by ring,
      show r+(n+1) = r+1+n by omega]
    apply h.trans
    apply Runs.step _ (ih (r+1))
    rw [tick_cfg]
    simp [codeFor,clip_val (prime_le i),execute,cfg]

theorem exact_division (n : ℕ) :
    Runs P (cfg (.divide i p z 0) (primeAt i*n) 0) (cfg (.main p) n 0) := by
  have h := full_blocks P i p z 0 0 n
  simp only [zero_add] at h
  apply h.trans
  have hh := restore P i p true 0 n
  simp only [factor,ite_true,one_mul,zero_add] at hh
  apply Runs.step _ hh
  rw [tick_cfg]
  simp [codeFor,execute,cfg,(prime i).ne_zero.symm]

theorem division_failure {a : ℕ} (hn : ¬primeAt i ∣ a) :
    Runs P (cfg (.divide i p z 0) a 0) (cfg (.main z) a 0) := by
  let n := a / primeAt i
  let r := a % primeAt i
  have hr : r < primeAt i := Nat.mod_lt _ (prime i).pos
  have hr₀ : r ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have he : r + primeAt i*n = a := Nat.mod_add_div _ _
  have h := full_blocks P i p z r 0 n
  rw [he,zero_add] at h
  apply h.trans
  have h' := take_block P i p z 0 n r 0 (by simpa using hr.le)
  simp only [zero_add] at h'
  apply h'.trans
  have hh := (fill P i z false 0 n r (hr.le.trans (prime_le i))).trans
    (restore P i z false (0+r) n)
  simp only [factor,Bool.false_eq_true,ite_false,zero_add,he] at hh
  apply Runs.step _ hh
  rw [tick_cfg]
  simp [codeFor,clip_val (hr.le.trans (prime_le i)),hr.ne,hr₀,execute,cfg]

end Counter
end OpenLoop
end
