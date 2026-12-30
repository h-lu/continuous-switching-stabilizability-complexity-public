module

public import OpenSwitch.Proofs.Weight

/-!
Bound every prefix of the digit routines, including unfinished scans and guessed splits.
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

def GoodOp (a : DigitOp) := cc a.a = 0 ∧ cc a.b = 0

theorem safe_mono (h : Safe digitMove U c z) (he : ∀ x, U x → V x) :
    Safe digitMove V c z := by
  induction c generalizing z with
  | skip => exact he _ h
  | atom => exact ⟨he _ h.1,fun _ hx => he _ (h.2 _ hx)⟩
  | net s t src dst f ih => exact ⟨he _ h.1,fun i _ hp => ih i (h.2 _ _ hp)⟩

theorem safe_and (h : Safe digitMove U c z) (g : Safe digitMove V c z) :
    Safe digitMove (fun x => U x ∧ V x) c z := by
  induction c generalizing z with
  | skip => exact ⟨h,g⟩
  | atom => exact ⟨⟨h.1,g.1⟩,fun _ hx => ⟨h.2 _ hx,g.2 _ hx⟩⟩
  | net s t src dst f ih => exact ⟨⟨h.1,g.1⟩,fun i _ hp => ih i (h.2 _ _ hp) (g.2 _ _ hp)⟩

structure Controlled (c : Script) : Prop where
  valid : All GoodOp c
  bound : ∀ B : ℕ, ∃ B', ∀ z, Sized B z → Safe digitMove (Sized B') c z

theorem Controlled.mul (hc : Controlled c) (hd : Controlled d) : Controlled (c*d) := by
  refine ⟨?_,fun B => ?_⟩
  · rintro (_|_)
    · exact hc.valid
    · exact hd.valid
  · obtain ⟨B₁,h₁⟩ := hc.bound B
    obtain ⟨B₂,h₂⟩ := hd.bound B₁
    refine ⟨max B₁ B₂,fun z hz => (safe_mono (h₁ z hz)
      (fun _ h => h.mono (le_max_left _ _))).mul fun y hy => ?_⟩
    exact safe_mono (h₂ y ((h₁ z hz).out hy)) fun _ h => h.mono (le_max_right _ _)

theorem Controlled.add (hc : Controlled c) (hd : Controlled d) : Controlled (c+d) := by
  refine ⟨?_,fun B => ?_⟩
  · rintro (_|_)
    · exact hc.valid
    · exact hd.valid
  · obtain ⟨B₁,h₁⟩ := hc.bound B
    obtain ⟨B₂,h₂⟩ := hd.bound B
    exact ⟨max B₁ B₂,fun z hz => (safe_mono (h₁ z hz)
      (fun _ h => h.mono (le_max_left _ _))).add
        (safe_mono (h₂ z hz) fun _ h => h.mono (le_max_right _ _))⟩

theorem control_del (a : Poly) (e : ℤ) (b : Poly) : Controlled (del a e b) := by
  refine ⟨show cc (X*a) = 0 ∧ cc (X*b) = 0 by simp,fun B => ?_⟩
  obtain ⟨B',hB,h⟩ := del_size a b e B
  exact ⟨B',fun z hz => ⟨hz.mono hB,fun _ ht => h _ _ hz ht⟩⟩

theorem strip_loop (hc : All GoodOp c)
    (h : ∀ B z, Sized B z → Safe digitMove (Sized B) c z) : Controlled (star c) := by
  refine ⟨fun _ => hc,fun B => ⟨B,fun z hz => Safe.star hz fun y hy => h B y ?_⟩⟩
  induction hy with
  | refl => exact hz
  | tail _ ht ih => exact (h _ _ ih).out ht

theorem control_strip : Controlled (star strip) :=
  strip_loop (control_del 0 0 0).valid fun _ _ hz => ⟨hz,fun _ ht => strip_size hz ht⟩

theorem control_power (k : ℕ) : Controlled (strip^k) := by
  induction k with
  | zero => exact ⟨trivial,fun B => ⟨B,fun _ h => h⟩⟩
  | succ k ih => exact (control_del 0 0 0).mul ih

theorem control_loop (k : ℕ) : Controlled (star (strip^k)) := by
  apply strip_loop (control_power k).valid
  intro B z hz
  induction k generalizing z with
  | zero => exact hz
  | succ k ih =>
    have hh : Safe digitMove (Sized B) strip z := ⟨hz,fun _ ht => strip_size hz ht⟩
    exact hh.mul fun _ ht => ih _ (strip_size hz ht)

theorem control_scan (a : Poly) (e : ℤ) (b : Poly) : Controlled (scan a e b) :=
  (control_del a e b).add ((control_del a 0 0).mul (control_strip.mul (control_del 0 e b)))

theorem control_guess : Controlled guessOne := (control_loop 1).mul (control_del 0 0 (-1))

theorem control_cutoff (k : ℕ) : Controlled (cutoff k) := (control_power k).mul (control_scan 0 1 0)

theorem controlled (a : NumberOp) : Controlled (macroCode a) := by
  have h₁ : Controlled read₁ := control_scan _ _ _
  have h₂ : Controlled read₂ := control_scan _ _ _
  have hm : Controlled readNeg := control_scan _ _ _
  have hl : Controlled readLast := control_scan _ _ _
  have hf : Controlled fixSign := control_scan _ _ _
  have he : Controlled encodeNeg := control_scan _ _ _
  have hc : Controlled checkEnd := hl.mul (h₂.mul hm)
  have ht : Controlled finish₂ := hm.mul (hm.mul hf)
  cases a with
  | inc => exact control_scan _ _ _
  | residue k r =>
    simp only [macroCode,residue]
    split
    · exact (control_power _).mul ((control_loop _).mul (control_del _ _ _))
    · exact ⟨fun i => i.elim,fun B => ⟨B,fun _ hz => Safe.select hz fun i => i.elim⟩⟩
  | twoThirds =>
    exact (control_cutoff _).mul (control_guess.mul
      ((h₁.mul (h₁.mul hc)).mul (control_guess.mul (he.mul ht))))
  | threeQuarters =>
    exact (control_cutoff _).mul (control_guess.mul
      ((h₁.mul (h₁.mul (h₁.mul hc))).mul (control_guess.mul (control_guess.mul (he.mul (hm.mul ht))))))

end Digit
end OpenLoop
end
