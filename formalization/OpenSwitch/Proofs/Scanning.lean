module

public import OpenSwitch.Proofs.Trial

/-!
Implement the complete digit scan and describe both successful and impossible traversals.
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

def strip := del 0 0 0
def seek (e : ℤ) (b : Poly) := star strip * del 0 e b
def scan (a : Poly) (e : ℤ) (b : Poly) := del a e b + del a 0 0 * seek e b

theorem Trial.reshape (h : Trial c z H (Shows P Q)) (hp : P = R) (hq : Q = S) :
    Trial c z H (Shows R S) := hp ▸ hq ▸ h

theorem read (h : Rep z (X*P) Q) (hb : |cc P| ≤ 3) :
    Trial (del a e b) z (cc P = e) (Shows (P-C e*(Q+a*(X*P))) (Q+a*(X*P)+b*(P-C e*(Q+a*(X*P))))) := by
  by_cases he : cc P = e
  · have hr := read_one (a := a) (b := b) h he (he ▸ hb)
    exact ⟨fun _ => hr.live trivial,fun _ hy => ⟨he,(hr.sound _ hy).2⟩,hr.safe⟩
  · have hd := miss (a := a) (b := b) (e := e)
      (show Small z from ⟨h.norm,by rw [digit,h.coeff]; exact hb⟩) (h.coeff ▸ he : cc z.1 ≠ e)
    exact ⟨fun ht => (he ht).elim,fun _ ht => (hd.unreachable ht).elim,hd.safe⟩

theorem step_zero (h : Rep z (X*P) Q) (h₀ : cc P = 0) :
    Stage (del a 0 b) z (Shows P (Q+a*(X*P)+b*P)) :=
  (read_one h h₀ (by decide)).reshape (by simp) (by simp)

theorem strip_zero (h : Rep z (X*P) Q) (h₀ : cc P = 0) :
    Stage strip z (Shows P Q) :=
  (step_zero (a := 0) (b := 0) h h₀).reshape rfl (by simp)

theorem D_succ (n : ℕ) (P : Poly) : D (n+1)*P = X*(D n * P) := by
  rw [D_add,D₁]; ring

theorem seek_trial (h : Rep z (D n*P) Q) (hn : 0 < n) (hp : cc P ≠ 0)
    (hb : |cc P| ≤ 3) (he : e ≠ 0) :
    Trial (seek e b) z (cc P = e) (Shows (P-C e*Q) (Q+b*(P-C e*Q))) := by
  induction n generalizing z with
  | zero => omega
  | succ n ih =>
    rw [D_succ] at h
    cases n with
    | zero =>
      rw [D₀,one_mul] at h
      exact (choice_star _ _).left
        ((read (a := 0) h hb).reshape (by simp) (by simp))
        (((read (a := 0) (e := 0) (b := 0) h hb).fail hp).stop _)
    | succ j =>
      have h₀ : cc (D (j+1)*P) = 0 := by simp [cc_D (Nat.succ_pos _)]
      exact (choice_star _ _).right
        ((read h (by rw [h₀]; decide)).fail (h₀.symm ▸ Ne.symm he))
        ((strip_zero h h₀).next fun _ hy => ih hy (Nat.succ_pos j))

theorem scan_trial (h : Rep z (D n*P) Q) (hn : 0 < n) (hp : cc P ≠ 0)
    (hb : |cc P| ≤ 3) (he : e ≠ 0) :
    let L := Q+a*(D n*P)
    Trial (scan a e b) z (cc P = e) (Shows (P-C e*L) (L+b*(P-C e*L))) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [D_succ] at h ⊢
    cases n with
    | zero =>
      rw [D₀,one_mul] at h ⊢
      exact (choice_add _ _).left (read h hb)
        (((read (e := 0) (b := 0) (a := a) h hb).fail hp).stop _)
    | succ j =>
      have h₀ : cc (D (j+1)*P) = 0 := by simp [cc_D (Nat.succ_pos _)]
      refine (choice_add _ _).right
        ((read h (by rw [h₀]; decide)).fail (h₀.symm ▸ Ne.symm he)) ?_
      refine (step_zero (a := a) (b := 0) h h₀).next fun _ hy => ?_
      exact (seek_trial hy (Nat.succ_pos _) hp hb he).reshape (by simp) (by simp)

variable {a' : Poly} {f : ℤ}

theorem pass_scan (h : Rep z P Q) (hn : 0 < n) (R : Poly) (hp : P = D n*R)
    (hr : cc R = e) (he : e ≠ 0) (hb : |e| ≤ 3) (h₁ : R - C e*(Q+a*P) = S)
    (h₂ : Q+a*P+b*S = a') :
    Stage (scan a e b) z (Shows S a') := by
  subst P
  exact ((scan_trial (a := a) (b := b) h hn (hr ▸ he) (hr ▸ hb) he).pass hr).reshape h₁ (by rw [h₁,h₂])

theorem fail_scan (h : Rep z P Q) (hn : 0 < n) (R : Poly) (hp : P = D n*R)
    (hr : cc R = f) (hf : f ≠ 0) (hb : |f| ≤ 3) (he : e ≠ 0) (hne : f ≠ e) :
    Dead (scan a e b) z := by
  subst P
  subst f
  exact (scan_trial h hn hf hb he).fail hne

end Digit
end OpenLoop
end
