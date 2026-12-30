module

public import OpenSwitch.Proofs.Controlled

/-!
Expand integer edges into digit diagrams, preserving terminal reachability and all reachable
prefixes.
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

variable {k : ℕ} (M : Program k NumberOp)

abbrev Ix := Fin M.arcs.length
abbrev src (i : Ix M) := (M.arcs.get i).1
abbrev dst (i : Ix M) := (M.arcs.get i).2.2
abbrev cmd (i : Ix M) := (M.arcs.get i).2.1
abbrev pathN := GraphCode.Path (src M) (dst M) (fun i => numberMove (cmd M i))
abbrev pathD := GraphCode.Path (src M) (dst M) (fun i => Run digitMove (macroCode (cmd M i)))

def copyCode : Script := .net M.initial M.terminal (src M) (dst M) (fun i => macroCode (cmd M i))
def digitCode := copyCode M * cutoff 1

theorem lifted {p : Fin k} (h : pathN M M.initial p 1 n) :
    0 < n ∧ ∃ y, pathD M M.initial p (periodic 1) y ∧ Period n y := by
  refine h.inv (J := fun q r => 0 < r ∧ ∃ y,
    pathD M M.initial q (periodic 1) y ∧ Period r y)
    ⟨by decide,_,.refl,period_rep (by decide)⟩ ?_
  rintro i x y ⟨hx,w,hw,hp⟩ hy
  obtain ⟨ht,v,hv,he⟩ := macro_in (cmd M i) hp hx hy
  exact ⟨ht,v,hw.trans (.one i hv),he⟩

theorem projected {p : Fin k} (h : pathD M M.initial p (periodic 1) z) :
    ∃ r, 0 < r ∧ pathN M M.initial p 1 r ∧ Period r z := by
  refine h.inv (J := fun q y => ∃ r, 0 < r ∧ pathN M M.initial q 1 r ∧ Period r y)
    ⟨1,by decide,.refl,period_rep (by decide)⟩ ?_
  rintro i x y ⟨r,hr,hw,hp⟩ hy
  obtain ⟨s,hs,ht,he⟩ := macro_out (cmd M i) hp hr hy
  exact ⟨s,ht,hw.trans (.one i hs),he⟩

theorem projected_end (h : Run digitMove (digitCode M) (periodic 1) z) :
    ∃ n, 2 ≤ n ∧ Reaches M numberMove 1 M.terminal n ∧ Period n z := by
  obtain ⟨y,hy,ht⟩ := run_mul.mp h
  obtain ⟨r,hr,hw,hp⟩ := projected M (p := M.terminal) hy
  obtain ⟨hh,he⟩ := (test_cutoff hp hr 1).sound _ ht
  exact ⟨r,hh,(from_run M _ _ _).mp hw,he⟩

theorem lifted_end (hn : 2 ≤ n) (h : Reaches M numberMove 1 M.terminal n) :
    ∃ z, Run digitMove (digitCode M) (periodic 1) z ∧ Period n z := by
  obtain ⟨hr,y,hw,hp⟩ := lifted M (p := M.terminal) ((from_run M _ _ _).mpr h)
  have ht := test_cutoff hp hr 1
  obtain ⟨w,he⟩ := ht.live hn
  exact ⟨w,run_mul.mpr ⟨y,hw,he⟩,(ht.sound _ he).2⟩

theorem digit_valid : All GoodOp (digitCode M) := by
  rintro (_|_)
  · exact fun i => (controlled (cmd M i)).valid
  · exact (control_cutoff _).valid

theorem digit_safe :
    ∃ B, Safe digitMove (fun x => Small x ∧ Sized B x) (digitCode M) (periodic 1) := by
  choose b hb using fun i => (controlled (cmd M i)).bound 2
  obtain ⟨b₀,h₀⟩ := (control_cutoff 1).bound 2
  let B := max 2 (max b₀ (Finset.univ.sup b))
  have h₁ : Period 1 (periodic 1) := period_rep (by decide)
  have hc : Safe digitMove (fun x => Small x ∧ Sized B x) (copyCode M) (periodic 1) := by
    refine ⟨⟨h₁.mono_small (by decide),(period_size h₁ (by decide)).mono (le_max_left _ _)⟩,?_⟩
    intro i z hz
    obtain ⟨r,hr,_,hp⟩ := projected M hz
    exact safe_and (macro_safe _ hp hr) (safe_mono (hb i z (period_size hp hr)) fun _ ht =>
      ht.mono ((Finset.le_sup (f := b) (Finset.mem_univ i)).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨B,hc.mul fun z hz => ?_⟩
  obtain ⟨r,hr,_,hp⟩ := projected M (p := M.terminal) hz
  have ht := test_cutoff hp hr 1
  exact safe_and (ht.safe fun _ he => (ht.sound _ he).2.mono_small hr)
    (safe_mono (h₀ z (period_size hp hr)) fun _ he =>
      he.mono ((le_max_left _ _).trans (le_max_right _ _)))

theorem digit_program :
    ∃ (l : ℕ) (G : Program l DigitOp) (B : ℕ), DigitBounds G B ∧
      ∀ n, Terminal G n ↔ 2 ≤ n ∧ Reaches M numberMove 1 M.terminal n := by
  obtain ⟨l,G,hn,hg,hs,hc,hb⟩ := GraphCode.compile _ digitMove (digit_valid M)
  obtain ⟨B,hB⟩ := digit_safe M
  refine ⟨l,G,B,⟨hn,hg,?_⟩,?_⟩
  · intro i z hz
    obtain ⟨⟨hu,hd⟩,hw⟩ := hb _ _ hB _ _ hz
    refine ⟨hu,hd,hw,?_⟩
    rintro rfl
    obtain ⟨n,he,_,hp⟩ := projected_end M (hs _ _ hz)
    exact ⟨n,he,hp.eq (period_rep (by omega))⟩
  · intro n
    constructor
    · rintro ⟨he,z,hz,ht⟩
      obtain ⟨r,hr,hw,hp⟩ := projected_end M (hs _ _ hz)
      have : r = n := period_inj (by omega) (by omega)
        (eq_trans ((period_rep (by omega : 0 < r)).eq hp) ht)
      exact ⟨he,this ▸ hw⟩
    · rintro ⟨he,hw⟩
      obtain ⟨z,hz,hp⟩ := lifted_end M he hw
      have ht := hp.eq (period_rep (by omega))
      refine ⟨he,z,hc _ _ ?_ hz,ht⟩
      rintro rfl
      have := period_inj (by decide : 0 < 1) (by omega) ht
      omega

end Digit
end OpenLoop
end
