module

public import OpenSwitch.Proofs.LookAhead

/-!
Describe bounded runs by cells in space and time and prove the rule for the next local window.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Turing TM2
namespace Tableau
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
variable {M : FinTM2}

abbrev State (M : FinTM2) := Cfg M.Γ M.Λ M.σ
abbrev Cell (M : FinTM2) := Snapshot M.Γ M.Λ M.σ
def reach (M : FinTM2) := Finset.univ.sup (fun l => depth (M.m l))
theorem depth_le (l : M.Λ) : depth (M.m l) ≤ reach M :=
  Finset.le_sup (f := fun l => depth (M.m l)) (Finset.mem_univ _)

def advance (M : FinTM2) (x : State M) : State M := (TM2.step M.m x).getD x
def ticks (M : FinTM2) (x : State M) (n : ℕ) := (advance M)^[n] x

@[simp] theorem ticks_zero (x : State M) : ticks M x 0 = x := rfl
theorem ticks_succ (x : State M) (j : ℕ) : ticks M x (j+1) = advance M (ticks M x j) :=
  Function.iterate_succ_apply' _ _ _

theorem adv_length (x : State M) (k : M.K) :
    ((advance M x).stk k).length ≤ (x.stk k).length + reach M := by
  rcases x with ⟨_|l,v,s⟩
  · exact Nat.le_add_right _ _
  · exact (stepLength (M.m l) v s k).trans (Nat.add_le_add_left (depth_le _) _)

theorem ticks_length (x : State M) (k : M.K) (j : ℕ) :
    ((ticks M x j).stk k).length ≤ (x.stk k).length + j*reach M := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ticks_succ,Nat.succ_mul,← add_assoc]
    exact (adv_length ..).trans (Nat.add_le_add_right ih _)

def beginAt (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (s : Bits) : State M :=
  initList M (s.map e.invFun)
def endAt (M : FinTM2) (e : M.Γ M.k₁ ≃ Bool) (s : Bits) : State M :=
  haltList M (s.map e.invFun)

theorem start_length (e : M.Γ M.k₀ ≃ Bool) (s : Bits) (k : M.K) :
    ((beginAt M e s).stk k).length ≤ s.length := by
  simp only [beginAt,initList]
  by_cases h : k = M.k₀
  · subst k; simp
  · simp [h]

theorem at_output {x y : State M} {j : ℕ}
    (h : (flip bind (TM2.step M.m))^[j] (some x) = some y) : ticks M x j = y := by
  induction j generalizing y with
  | zero => exact Option.some.inj h
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at h
    cases he : (flip bind (TM2.step M.m))^[j] (some x) with
    | none => rw [he] at h; contradiction
    | some z =>
      rw [he] at h
      change TM2.step M.m z = some y at h
      rw [ticks_succ,ih he,advance,h]
      rfl

theorem output_ticks {f : Bits → Bits}
    (h : Turing.TM2ComputableInPolyTime (id : Bits → Bits) id f)
    (s : Bits) (n : ℕ) (hn : h.time.eval s.length ≤ n) :
    ticks h.tm (beginAt h.tm h.inputAlphabet s) n = endAt h.tm h.outputAlphabet (f s) := by
  have ht := h.outputsFun s
  have hs : ht.steps ≤ n := ht.steps_le_m.trans hn
  have he : ticks h.tm (beginAt h.tm h.inputAlphabet s) ht.steps =
      endAt h.tm h.outputAlphabet (f s) := at_output ht.evals_in_steps
  clear hn
  induction n,hs using Nat.le_induction with
  | base => exact he
  | succ j hj ih =>
    rw [ticks_succ,ih]
    rfl

theorem end_stack (e : M.Γ M.k₁ ≃ Bool) (s : Bits) :
    (endAt M e s).stk M.k₁ = s.map e.invFun := by simp [endAt,haltList]

abbrev Probe (M : FinTM2) := {w : Bits // w.length ≤ reach M}
instance (M : FinTM2) : Finite (Probe M) := List.finite_length_le _ _
abbrev Sight (M : FinTM2) := Probe M → Symbol M.Γ
abbrev Window (M : FinTM2) := (Option M.Λ × M.σ) × Sight M × Sight M
def window (M : FinTM2) (x : State M) (j : ℕ) : Window M :=
  ((x.l,x.var),fun w => read x.stk (offset 0 w),fun w => read x.stk (offset j w))

theorem localAdvance {x y : State M} {j l : ℕ} (he : window M x j = window M y l) :
    snap (advance M x) j = snap (advance M y) l := by
  have ht : Near (reach M) x.stk 0 y.stk 0 :=
    fun w hw => congrFun (congrArg Prod.fst (congrArg Prod.snd he)) ⟨w,hw⟩
  have hj : Near (reach M) x.stk j y.stk l :=
    fun w hw => congrFun (congrArg Prod.snd (congrArg Prod.snd he)) ⟨w,hw⟩
  have hc : (x.l,x.var) = (y.l,y.var) := congrArg Prod.fst he
  rcases x with ⟨a,b,s⟩
  rcases y with ⟨a',b',t⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
  cases a with
  | none => exact Prod.ext rfl hj.here
  | some z => exact localStep (M.m z) _ (ht.mono (depth_le _)) (hj.mono (depth_le _))

def nextCell (M : FinTM2) (w : Window M) : Cell M :=
  if h : ∃ v : State M × ℕ, window M v.1 v.2 = w then
    snap (advance M h.choose.1) h.choose.2 else
    ((none,M.initialState),false,fun _ => none)

theorem next_window (x : State M) (j : ℕ) :
    nextCell M (window M x j) = snap (advance M x) j := by
  have h : ∃ v : State M × ℕ, window M v.1 v.2 = window M x j := ⟨(x,j),rfl⟩
  rw [nextCell,dite_eq_left h]
  exact localAdvance h.choose_spec

end Tableau

end OpenLoop.Timed
end
