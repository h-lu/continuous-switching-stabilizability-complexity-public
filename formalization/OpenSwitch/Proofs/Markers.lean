module

public import OpenSwitch.Proofs.Skipping

/-!
Read periodic digit markers and verify the cutoff, congruence and residue checks.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Digit
open GraphCode GraphCode.Code Relation Polynomial

variable {z t u : FractionZ} {P Q R S a b : Poly} {e : ℤ}

variable {c d g : Script} {U V : FractionZ → Prop} {H : Prop}

abbrev Period (n : ℕ) := Shows (D n) (1-D n)

theorem Trial.cont (h : Trial c z H U) {K : Prop}
    (hd : H → ∀ y, U y → Trial d y K V) : Trial (c*d) z (H ∧ K) V := by
  by_cases hh : H
  · exact ((h.pass hh).next (hd hh)).iff (by simp [hh])
  · exact ((h.fail hh).stop d).weaken (by simp [hh])

abbrev read₁ := scan 0 1 0
abbrev read₂ := scan 0 2 0
abbrev readNeg := scan 0 (-1) 0
abbrev readLast := scan 0 1 1
abbrev fixSign := scan (-2) (-1) (-2)
abbrev increase := scan (1-X) 1 0
def cutoff (k : ℕ) := strip^k * read₁

theorem increment (h : Period n z) (hn : 0 < n) : Stage increase z (Period (n+1)) := by
  apply pass_scan h hn 1 (by ring) (by simp) (by decide) (by decide)
  · rw [D_add,D₁,map_one]; ring
  · rw [D_add,D₁]; ring

theorem restore (h : Rep z (-D n) (1-D n)) (hn : 0 < n) :
    Stage fixSign z (Period n) := by
  apply pass_scan h hn (-1) (by ring) (by simp) (by decide) (by decide)
  · simp; ring
  · ring

theorem negative_repeat (h : Rep z (-D n) (1-D n)) (hn : 0 < n) :
    Stage readNeg z (Shows (-D n) (1-D n)) := by
  apply pass_scan h hn (-1) (by ring) (by simp) (by decide) (by decide)
  · simp; ring
  · ring

theorem test_cutoff (h : Period n z) (hn : 0 < n) (k : ℕ) : Trial (cutoff k) z (k < n) (Period n) := by
  refine ((zeros h hn k).cont (K := True) (V := Period n) ?_).iff (by simp)
  intro hk y hy
  apply pass_scan hy (show 0 < n-k by omega) 1 (by ring) (by simp) (by decide) (by decide)
  · simp
  · ring

theorem read_end (h : Rep z (D m) (1-D n)) (hm : 0 < m) :
    Trial (del 0 1 0) z (m = 1) (Period n) := by
  obtain _|m := m
  · omega
  rw [D_add,D₁,mul_comm] at h
  cases m with
  | zero =>
    rw [D₀] at h
    exact ((read_one (a := 0) (e := 1) (b := 0) h (by simp) (by decide)).reshape
      (by simp) (by simp)).iff (by simp)
  | succ m =>
    exact ((read h (by simp [cc_D (Nat.succ_pos _), show (0 : ℤ) ≤ 3 by decide])).fail
      (by simp [cc_D (Nat.succ_pos _)])).weaken (by omega)

def congruence (k j : ℕ) := strip^j * (star (strip^k) * del 0 1 0)

theorem test_congruence (h : Period n z) (hn : 0 < n) (k j : ℕ) :
    Trial (congruence k j) z (∃ i, n = j+1+i*k) (Period n) := by
  refine ((zeros h hn j).cont (K := ∃ i, i*k < n-j ∧ n-j-i*k = 1) (V := Period n)
    (fun hj _ hy => (skip_star hy (by omega) k).join
      (F := fun i => n-j-i*k = 1) (fun i hi _ he => read_end he (by omega)) Iff.rfl)).iff ?_
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨by omega,i,by omega,by omega⟩
  · rintro ⟨_,i,_,_⟩
    exact ⟨i,by omega⟩

def residue (k r : ℕ) : Script :=
  if 0 < k ∧ r < k then congruence k (if r = 0 then k-1 else r-1)
  else select (fun _ : Empty => (1 : Script))

theorem test_residue (h : Period n z) (hn : 0 < n) (k r : ℕ) :
    Trial (residue k r) z (0 < k ∧ n%k = r) (Period n) := by
  unfold residue
  split
  next hk =>
    apply (test_congruence h hn _ _).iff
    have hh := Nat.mod_add_div n k
    rw [mul_comm k] at hh
    constructor
    · rintro ⟨_,he⟩
      split
      next hr =>
        have hx : 0 < n/k := by
          by_contra! hx
          rw [Nat.eq_zero_of_le_zero hx,zero_mul] at hh
          omega
        have hy : k ≤ n/k*k := by simpa using Nat.mul_le_mul_right k hx
        exact ⟨n/k-1,by rw [Nat.sub_mul,one_mul]; omega⟩
      next hr => exact ⟨n/k,by omega⟩
    · rintro ⟨i,hi⟩
      refine ⟨hk.1,?_⟩
      rw [hi,Nat.add_mul_mod_self_right]
      split
      next hr => rw [Nat.sub_add_cancel hk.1,Nat.mod_self,hr]
      next hr => rw [Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt hk.2]
  next hk =>
    constructor
    · rintro ⟨hp,rfl⟩
      exact (hk ⟨hp,Nat.mod_lt _ hp⟩).elim
    · intro _ hy
      exact (run_select.mp hy).elim (fun i _ => i.elim)
    · exact fun _ => Safe.select (h.mono_small hn) (fun i => i.elim)

end Digit
end OpenLoop
end
