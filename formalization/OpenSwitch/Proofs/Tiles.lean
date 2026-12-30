module

public import OpenSwitch.Proofs.Padding

/-!
Encode verifier configurations by tiles and realize the local constraints along a bounded
accepting run.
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

structure Tile (M : FinTM2) where
  ink : Option Bool
  now : Cell M
  top : Sight M
  side : Sight M

def Tile.view (z : Tile M) : Window M := (z.now.1,z.top,z.side)

instance (M : FinTM2) : Inhabited (Tile M) :=
  ⟨⟨none,((none,M.initialState),blank M),fun _ => blank M,fun _ => blank M⟩⟩

instance (M : FinTM2) [∀ k, Finite (M.Γ k)] : Finite (Tile M) := by
  refine Finite.of_injective (fun z : Tile M => (z.ink,z.now,z.top,z.side)) ?_
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
  simp

structure Task (M : FinTM2) where
  source : M.Γ M.k₀ ≃ Bool
  target : M.Γ M.k₁ ≃ Bool
  text : Bits
  extra : ℕ
  time : ℕ

namespace Task
variable (q : Task M)
def width := q.text.length + q.extra + q.time * reach M + 2
theorem wide : 2 ≤ q.width := by unfold width; omega
abbrev Slot := Fin (q.time+1) × Fin q.width
def fixed (t j : ℕ) (a : Tile M) :=
  (t = 0 →
    (j < q.text.length → a.ink = q.text[j]?) ∧
    (q.text.length+q.extra ≤ j → a.ink = none) ∧
    a.now = initial M q.source j a.ink) ∧
  (t = q.time → a.now = snap (endAt M q.target [true]) j)

def check (q : Task M) (i : ℕ) (z : Symbol M.Γ) (k : ℕ) (b : Tile M) :=
  (q.width ≤ i → z = blank M) ∧ (i = k → z = b.now.2)

def row (j : ℕ) (a : Tile M) (k : ℕ) (b : Tile M) :=
  ∀ w : Probe M, q.check (offset 0 w) (a.top w) k b ∧ q.check (offset j w) (a.side w) k b

def rule (t j : ℕ) (a : Tile M) (u k : ℕ) (b : Tile M) : Prop :=
  q.fixed t j a ∧
  (t = 0 → u = 0 → j < k → a.ink = none → b.ink = none) ∧
  (t = u → q.row j a k b) ∧
  (t+1 = u → j = k → b.now = nextCell M a.view)

def fits (z : q.Slot → Tile M) : Prop :=
  ∀ t : Fin (q.time+1), ∀ j : Fin q.width, ∀ u : Fin (q.time+1), ∀ k : Fin q.width,
    q.rule t.val j.val (z (t,j)) u.val k.val (z (u,k))

def accepts : Prop :=
  ∃ y : Bits, y.length ≤ q.extra ∧
    ticks M (beginAt M q.source (q.text++y)) q.time = endAt M q.target [true]

def runner (y : Bits) (t : ℕ) := ticks M (beginAt M q.source (q.text++y)) t

theorem space {y : Bits} (hy : y.length ≤ q.extra) {t : ℕ} (ht : t ≤ q.time) (k : M.K) :
    ((q.runner y t).stk k).length ≤ q.width := by
  refine (ticks_length _ _ _).trans ?_
  have h := start_length q.source (q.text++y) k
  rw [List.length_append] at h
  have hh := Nat.mul_le_mul_right (reach M) ht
  unfold width
  omega

def showRow (y : Bits) (t j : ℕ) : Tile M :=
  let x := q.runner y t
  ⟨(q.text++y)[j]?,snap x j,fun w => read x.stk (offset 0 w),fun w => read x.stk (offset j w)⟩

theorem realizes (h : q.accepts) : ∃ z, q.fits z := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨fun z => q.showRow y z.1.val z.2.val,?_⟩
  intro t j u k
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro ht
    simp only [showRow,ht]
    refine ⟨fun h => List.getElem?_append_left h,
      fun h => List.getElem?_eq_none (by rw [List.length_append]; omega),
      (initial_eq ..).symm⟩
  · intro ht
    simp only [showRow,runner,ht,he]
  · intro _ _ hj h
    exact List.getElem?_eq_none ((List.getElem?_eq_none_iff.mp h).trans hj.le)
  · intro h w
    have ht := Nat.le_of_lt_succ t.isLt
    have hc (i : ℕ) : q.check i (read (q.runner y t).stk i) k.val (q.showRow y u k) := by
      refine ⟨fun hi => read_blank (x := q.runner y t) (by have := q.wide; omega) hi
        (q.space hy ht),?_⟩
      intro hi
      rw [hi,h]
      rfl
    exact ⟨hc _,hc _⟩
  · intro ht hj
    change snap (q.runner y u) k = nextCell M (window M (q.runner y t) j)
    rw [← ht,hj,next_window]
    exact congrArg (fun s => snap s k) (ticks_succ _ _)
end Task

end Tableau

end OpenLoop.Timed
end
