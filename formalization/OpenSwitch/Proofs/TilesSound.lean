module

public import OpenSwitch.Proofs.Tiles
public import OpenSwitch.Proofs.Cost

/-!
Reconstruct an actual machine run from compatible observations at all positions and times.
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

namespace Task
variable {q : Task M} {z : q.Slot → Tile M}
def first (q : Task M) : Fin q.width := ⟨0,by have := q.wide; omega⟩

theorem readTape (h : q.fits z) :
    ∃ y : Bits, y.length ≤ q.extra ∧ ∀ j : Fin q.width,
      (z (0,j)).now = snap (q.runner y 0) j.val := by
  let f (j : ℕ) := if hj : j < q.width then (z (0,⟨j,hj⟩)).ink else none
  have he (j : Fin q.width) : f j.val = (z (0,j)).ink := by simp [f]
  have hf (j : Fin q.width) := (h 0 j 0 q.first).1.1 rfl
  have hr : ∃ y : Bits, y.length ≤ q.extra ∧ ∀ j, (q.text++y)[j]? = f j := by
    apply padded_prefix
    · intro j hj
      by_cases hl : j < q.width
      · rw [he ⟨j,hl⟩]; exact (hf _).2.1 hj
      · simp [f,hl]
    · intro j k hj hh
      by_cases hl : k < q.width
      · rw [he ⟨k,hl⟩]
        rw [he ⟨j,hj.trans hl⟩] at hh
        exact (h _ _ _ _).2.1 rfl rfl hj hh
      · simp [f,hl]
    · intro j hj
      have hl : j < q.width := by unfold width; omega
      rw [he ⟨j,hl⟩]; exact (hf _).1 hj
  obtain ⟨y,hy,hs⟩ := hr
  refine ⟨y,hy,fun j => ?_⟩
  rw [(hf j).2.2,← he,← hs,initial_eq]
  rfl

theorem seen {x : State M} (hx : ∀ k, (x.stk k).length ≤ q.width)
    {t : Fin (q.time+1)} (ht : ∀ k : Fin q.width, (z (t,k)).now = snap x k.val)
    {i : ℕ} {a : Symbol M.Γ} (h : ∀ k : Fin q.width, q.check i a k.val (z (t,k))) :
    a = read x.stk i := by
  by_cases hi : i < q.width
  · let k := (⟨i,hi⟩ : Fin q.width)
    rw [(h k).2 rfl,ht]; rfl
  · have hw : q.width ≤ i := le_of_not_gt hi
    rw [(h q.first).1 hw,read_blank (x := x) (by have := q.wide; omega) hw hx]

theorem follows (h : q.fits z) {y : Bits} (hy : y.length ≤ q.extra)
    (hi : ∀ j : Fin q.width, (z (0,j)).now = snap (q.runner y 0) j.val)
    (t : Fin (q.time+1)) (j : Fin q.width) :
    (z (t,j)).now = snap (q.runner y t) j.val := by
  obtain ⟨t,ht⟩ := t
  induction t generalizing j with
  | zero => exact hi j
  | succ t ih =>
    let u : Fin (q.time+1) := ⟨t,by omega⟩
    have hu : ∀ k : Fin q.width, (z (u,k)).now = snap (q.runner y t) k.val :=
      fun k => ih k u.2
    have hv : (z (u,j)).view = window M (q.runner y t) j := by
      have hw (k : Fin q.width) := (h u j u k).2.2.1 rfl
      have hh := q.space hy (Nat.le_of_lt_succ u.isLt)
      have hn := congrArg Prod.fst (hu j)
      refine Prod.ext hn (Prod.ext (funext fun w => ?_) (funext fun w => ?_))
      · exact seen hh hu (fun k => (hw k w).1)
      · exact seen hh hu (fun k => (hw k w).2)
    rw [(h u j ⟨t+1,ht⟩ j).2.2.2 rfl rfl,hv,next_window]
    exact congrArg (fun s => snap s j) (ticks_succ _ _).symm

theorem forces (h : q.fits z) :
    ∃ y : Bits, y.length ≤ q.extra ∧
    snap (q.runner y q.time) 0 = snap (endAt M q.target [true]) 0 := by
  obtain ⟨y,hy,hi⟩ := readTape h
  have h1 := follows h hy hi (Fin.last q.time) q.first
  have h2 := (h (Fin.last q.time) q.first 0 q.first).1.2 rfl
  exact ⟨y,hy,h1.symm.trans h2⟩

end Task

variable {v : Bits → Bool}

def query (h : TM2ComputableInPolyTime (id : Bits → Bits) id (fun w => [v w]))
    (p : Polynomial ℕ) (s : Bits) : Task h.tm :=
  ⟨h.inputAlphabet,h.outputAlphabet,frame s,p.eval s.length,
    h.time.eval ((frame s).length+p.eval s.length)⟩

theorem query_correct (h : TM2ComputableInPolyTime (id : Bits → Bits) id (fun w => [v w]))
    (p : Polynomial ℕ) (s : Bits) :
    (∃ z, (query h p s).fits z) ↔
      ∃ y : Bits, y.length ≤ p.eval s.length ∧ v (frame s ++ y) = true := by
  let q := query h p s
  have hout (y : Bits) (hy : y.length ≤ q.extra) :
      q.runner y q.time = endAt h.tm h.outputAlphabet [v (frame s++y)] := by
    apply output_ticks h
    apply eval_le
    rw [List.length_append]
    exact Nat.add_le_add_left hy _
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,hy,hr⟩ := Task.forces hz
    exact ⟨y,hy,last_inj h.outputAlphabet
      ((congrArg (fun x => snap x 0) (hout y hy)).symm.trans hr)⟩
  · rintro ⟨y,hy,hv⟩
    apply Task.realizes
    exact ⟨y,hy,(hout y hy).trans (by rw [hv]; rfl)⟩

end Tableau

end OpenLoop.Timed
end
