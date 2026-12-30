module

public import OpenSwitch.Proofs.Scanning

/-!
Skip zero digits and guess a length while bounding all prefixes, including unsuccessful
guesses.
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

structure Guesses (c : Script) (z : FractionZ) (A : ℕ → Prop) (T : ℕ → FractionZ → Prop) : Prop where
  live : ∀ i, A i → ∃ y, Run digitMove c z y ∧ T i y
  sound : ∀ y, Run digitMove c z y → ∃ i, A i ∧ T i y
  safe : Safe digitMove Small c z

variable {A : ℕ → Prop} {T : ℕ → FractionZ → Prop}

theorem Guesses.join (h : Guesses c z A T) {F : ℕ → Prop}
    (hd : ∀ i, A i → ∀ y, T i y → Trial d y (F i) U)
    (he : H ↔ ∃ i, A i ∧ F i) : Trial (c*d) z H U := by
  constructor
  · intro hH
    obtain ⟨i,hi,hf⟩ := he.mp hH
    obtain ⟨y,hy,ht⟩ := h.live _ hi
    obtain ⟨w,hw⟩ := (hd i hi y ht).live hf
    exact ⟨w,run_mul.mpr ⟨y,hy,hw⟩⟩
  · intro w hw
    obtain ⟨y,hy,hw⟩ := run_mul.mp hw
    obtain ⟨i,hi,ht⟩ := h.sound _ hy
    obtain ⟨hf,hu⟩ := (hd i hi y ht).sound _ hw
    exact ⟨he.mpr ⟨i,hi,hf⟩,hu⟩
  · intro hf
    refine h.safe.mul fun y hy => ?_
    obtain ⟨i,hi,ht⟩ := h.sound _ hy
    exact (hd i hi y ht).safe fun _ hw => hf _ (run_mul.mpr ⟨y,hy,hw⟩)

theorem Trial.weaken (h : Dead c z) (hh : ¬H) : Trial c z H U :=
  ⟨fun ht => (hh ht).elim,fun _ ht => (h.unreachable ht).elim,h.safe⟩

theorem Trial.iff (h : Trial c z H U) {K : Prop} (he : K ↔ H) : Trial c z K U :=
  ⟨fun hk => h.live (he.mp hk),fun _ hy => ⟨he.mpr (h.sound _ hy).1,(h.sound _ hy).2⟩,h.safe⟩

theorem Rep.mono_small (h : Rep z (D n) Q) (hn : 0 < n) : Small z := by
  obtain _|n := n
  · omega
  rw [D_add,D₁,mul_comm] at h
  refine ⟨h.norm,?_⟩
  rw [digit,h.coeff]
  cases n with
  | zero => simp [D₀]
  | succ _ => simp [cc_D (Nat.succ_pos _)]

theorem zero_first (h : Rep z (D (n+1)) Q) (hn : 0 < n) :
    Stage (del 0 0 b) z (Shows (D n) (Q+b*D n)) := by
  rw [D_add,D₁,mul_comm] at h
  exact (step_zero (a := 0) (b := b) h (cc_D hn)).reshape rfl (by simp)

theorem zero_impossible (h : Rep z (D 1) Q) : Dead (del 0 0 b) z := by
  apply miss (h.mono_small (by decide))
  rw [show D 1 = X*1 by simp [D₁]] at h
  simp [digit,h.coeff]

theorem zeros (h : Rep z (D n) Q) (hn : 0 < n) (k : ℕ) :
    Trial (strip^k) z (k < n) (Shows (D (n-k)) Q) := by
  induction k generalizing z n with
  | zero =>
    exact ⟨fun _ => ⟨z,rfl⟩,fun y hy => ⟨hn,(show z = y from hy) ▸ h⟩,
      fun _ => h.mono_small hn⟩
  | succ k ih =>
    obtain _|n := n
    · omega
    by_cases h₀ : 0 < n
    · have h₁ : Stage strip z (Shows (D n) Q) :=
        (zero_first (b := 0) h h₀).reshape rfl (by simp)
      rw [power_succ,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
      exact h₁.next fun _ hy => ih hy h₀
    · have : n = 0 := by omega
      subst n
      exact ((zero_impossible h).stop _).weaken (by omega)

theorem zeros_safe (h : Rep z (D n) Q) (hn : 0 < n) (k : ℕ) :
    Safe digitMove Small (strip^k) z := by
  apply (zeros h hn k).safe
  intro y hy
  obtain ⟨hk,hr⟩ := (zeros h hn k).sound _ hy
  exact hr.mono_small (by omega)

theorem skip_star (h : Rep z (D n) Q) (hn : 0 < n) (k : ℕ) :
    Guesses (star (strip^k)) z (fun i => i*k < n) (fun i => Shows (D (n-i*k)) Q) := by
  have hs (y) (hy : ReflTransGen (Run digitMove (strip^k)) z y) :
      ∃ i, i*k < n ∧ Rep y (D (n-i*k)) Q := by
    induction hy with
    | refl => exact ⟨0,by simpa using hn,by simpa using h⟩
    | tail ht ht' ih =>
      obtain ⟨i,hi,hr⟩ := ih
      obtain ⟨hk,hr'⟩ := (zeros hr (by omega) k).sound _ ht'
      exact ⟨i+1,by rw [Nat.succ_mul]; omega,by rw [Nat.succ_mul,← Nat.sub_sub]; exact hr'⟩
  refine ⟨?_,fun y hy => hs y (run_star.mp hy),
    Safe.star (h.mono_small hn) fun y hy => ?_⟩
  · intro i hi
    induction i with
    | zero => exact ⟨_,run_star.mpr .refl,by simpa using h⟩
    | succ i ih =>
      rw [Nat.succ_mul] at hi ⊢
      obtain ⟨y,hy,hr⟩ := ih (by omega)
      have hh := zeros hr (by omega) k
      obtain ⟨w,hw⟩ := hh.live (by omega)
      exact ⟨_,run_star.mpr ((run_star.mp hy).tail hw),by
        rw [← Nat.sub_sub]; exact (hh.sound _ hw).2⟩
  · obtain ⟨i,hi,hr⟩ := hs y hy
    exact zeros_safe hr (by omega) k

def guess (b : Poly) := star (strip^1) * del 0 0 b

theorem guesses (h : Rep z (D n) Q) (hn : 0 < n) :
    Guesses (guess b) z (fun r => 0 < r ∧ r < n) (fun r => Shows (D r) (Q+b*D r)) := by
  have hs := skip_star h hn 1
  have hh (y) (hy : Run digitMove (star (strip^1)) z y) :
      ∃ r, r < n ∧ Rep y (D (r+1)) Q := by
    obtain ⟨i,hi,hr⟩ := hs.sound _ hy
    simp only [mul_one] at hi hr
    exact ⟨n-i-1,by omega,by rw [show n-i-1+1=n-i by omega]; exact hr⟩
  constructor
  · rintro r ⟨hp,hr⟩
    obtain ⟨y,hy,he⟩ := hs.live (n-(r+1)) (by simp; omega)
    rw [mul_one,show n-(n-(r+1))=r+1 by omega] at he
    have hd := zero_first (b := b) he hp
    obtain ⟨u,hu⟩ := hd.live trivial
    exact ⟨u,run_mul.mpr ⟨y,hy,hu⟩,(hd.sound u hu).2⟩
  · intro u hu
    obtain ⟨y,hy,hu⟩ := run_mul.mp hu
    obtain ⟨r,hr,he⟩ := hh y hy
    by_cases hp : 0 < r
    · exact ⟨r,⟨hp,hr⟩,((zero_first he hp).sound u hu).2⟩
    · rw [show r = 0 by omega] at he
      exact ((zero_impossible he).unreachable hu).elim
  · refine hs.safe.mul fun y hy => ?_
    obtain ⟨r,_,he⟩ := hh y hy
    by_cases hp : 0 < r
    · exact (zero_first he hp).safe fun u hu =>
        ((zero_first he hp).sound u hu).2.mono_small hp
    · rw [show r = 0 by omega] at he
      exact (zero_impossible he).full

end Digit
end OpenLoop
end
