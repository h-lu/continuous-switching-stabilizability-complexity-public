module

public import OpenSwitch.Proofs.QuarticGradient
public import OpenSwitch.Proofs.CriticalCeiling

/-!
Index monomials by padded words of length 4n and locate five equal factors in any longer word.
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


abbrev Idx (n : ℕ) := Fin (4*n) → Option (Fin n)
def word (a : Idx n) : Word n := (List.ofFn a).filterMap id
def entries (x : Point n) (a : Idx n) := mono (word a) x
def countNodes (n : ℕ) := (n+1)^(4*n)

theorem nodes : Fintype.card (Idx n) = countNodes n := by
  simp [Idx,countNodes]
theorem word_short (a : Idx n) : (word a).length ≤ 4*n :=
  (List.length_filterMap_le ..).trans (by simp)

theorem word_all (l : Word n) (h : l.length ≤ 4*n) : ∃ a : Idx n, word a = l := by
  let s := l.map some ++ List.replicate (4*n - l.length) none
  have hl : s.length = 4*n := by simp [s]; omega
  have hh : ∃ a : Idx n, List.ofFn a = s := by
    unfold Idx
    rw [← hl]
    exact ⟨s.get,List.ofFn_get s⟩
  obtain ⟨a,ha⟩ := hh
  exact ⟨a,by simp [word,ha,s,List.filterMap_map]⟩

theorem nonzero_entries (x : Point n) : entries x ≠ 0 := by
  obtain ⟨a,ha⟩ := word_all ([] : Word n) (Nat.zero_le _)
  intro h
  simpa [entries,ha] using congrFun h a

theorem count_all (l : Word n) : ∑ i, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.count_cons,Finset.sum_add_distrib,ih]

theorem peel {i : Fin n} {l : Word n} {k : ℕ} (h : k ≤ l.count i) :
    ∃ v : Word n, v.length+k=l.length ∧ ∀ x, mono l x = x i ^ k * mono v x := by
  induction k generalizing l with
  | zero => exact ⟨l,by simp⟩
  | succ k ih =>
    have hi := List.count_pos_iff.mp (by omega : 0 < l.count i)
    have hc := List.count_le_length (a:=i) (l:=l)
    obtain ⟨v,hv,he⟩ := ih (l:=l.erase i) (by rw [List.count_erase_self]; omega)
    rw [List.length_erase_of_mem hi] at hv
    refine ⟨v,by omega,fun x => ?_⟩
    rw [mono_erase hi,he,pow_succ']
    ring

theorem peel_five {l : Word n} (h : 4*n < l.length) :
    ∃ i : Fin n, ∃ v : Word n, v.length+5=l.length ∧ ∀ x, mono l x = x i ^ 5 * mono v x := by
  have hi : ∃ i, 5 ≤ l.count i := by
    by_contra! ha
    have he := Finset.sum_le_card_nsmul Finset.univ (fun i => l.count i) 4
      (fun i _ => Nat.le_of_lt_succ (ha i))
    rw [count_all] at he
    simp at he
    omega
  exact ⟨hi.choose,peel hi.choose_spec⟩

end StrictReal
end OpenLoop
end
