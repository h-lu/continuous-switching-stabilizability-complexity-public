module

public import OpenSwitch.Proofs.Quantitative
public import OpenSwitch.Proofs.SparseTime

/-!
Bound the required magnitudes by double exponentials and choose polynomial lengths for the
squaring chains.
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


variable {ι : Type} {s f g : ι → ℕ}

def Exponential (s f : ι → ℕ) := ∃ h, Small s h ∧ ∀ i, f i ≤ 2 ^ h i
def DoubleExp (s f : ι → ℕ) := ∃ h, Exponential s h ∧ ∀ i, f i ≤ 2 ^ h i

theorem two_add_le {a b : ℕ} : 2^a + 2^b ≤ (2:ℕ)^(a+b+1) := by
  rw [pow_succ,mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega))

namespace Exponential

theorem of_small (h : Small s f) : Exponential s f :=
  ⟨f,h,fun _ => Nat.lt_two_pow_self.le⟩
theorem const (k : ℕ) : Exponential s (fun _ => k) := of_small (Small.const _)
theorem mono (h : Exponential s f) (e : ∀ i, g i ≤ f i) : Exponential s g :=
  let ⟨k,hk,he⟩ := h
  ⟨k,hk,fun i => (e i).trans (he i)⟩
theorem add (h : Exponential s f) (l : Exponential s g) :
    Exponential s fun i => f i + g i :=
  let ⟨_,ha,he⟩ := h
  let ⟨_,hb,hf⟩ := l
  ⟨_,(ha.add hb).add (Small.const 1),fun i => (Nat.add_le_add (he i) (hf i)).trans two_add_le⟩
theorem mul (h : Exponential s f) (l : Exponential s g) :
    Exponential s fun i => f i * g i :=
  let ⟨_,ha,he⟩ := h
  let ⟨_,hb,hf⟩ := l
  ⟨_,ha.add hb,fun i => by rw [pow_add]; exact Nat.mul_le_mul (he i) (hf i)⟩
theorem pow (h : Exponential s f) (l : Small s g) :
    Exponential s fun i => f i ^ g i :=
  let ⟨_,ha,he⟩ := h
  ⟨_,ha.mul l,fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (he i) _⟩
theorem dbl (h : Exponential s f) : DoubleExp s f :=
  ⟨f,h,fun _ => Nat.lt_two_pow_self.le⟩
theorem nodes (h : Small s f) : Exponential s (fun i => countNodes (f i)) :=
  (of_small (h.add (Small.const 1))).pow ((Small.const 4).mul h)
theorem row (h : Small s f) (k : Exponential s g) :
    Exponential s fun i => rowLimit (f i) (g i) :=
  let a := ((const 1).add ((const 4).mul k)).pow (Small.const 6)
  ((const 6).mul (k.mul a)).add ((of_small h).mul a)
end Exponential

def tower (k : ℕ) := 2^(2^k)

namespace DoubleExp

theorem const (k : ℕ) : DoubleExp s (fun _ => k) := (Exponential.const _).dbl
theorem mono (h : DoubleExp s f) (e : ∀ i, g i ≤ f i) : DoubleExp s g :=
  let ⟨k,hk,he⟩ := h
  ⟨k,hk,fun i => (e i).trans (he i)⟩
theorem add (h : DoubleExp s f) (l : DoubleExp s g) :
    DoubleExp s fun i => f i + g i :=
  let ⟨_,ha,he⟩ := h
  let ⟨_,hb,hf⟩ := l
  ⟨_,(ha.add hb).add (Exponential.const 1),fun i => (Nat.add_le_add (he i) (hf i)).trans two_add_le⟩
theorem mul (h : DoubleExp s f) (l : DoubleExp s g) :
    DoubleExp s fun i => f i * g i :=
  let ⟨_,ha,he⟩ := h
  let ⟨_,hb,hf⟩ := l
  ⟨_,ha.add hb,fun i => by rw [pow_add]; exact Nat.mul_le_mul (he i) (hf i)⟩
theorem pow (h : DoubleExp s f) (l : Exponential s g) :
    DoubleExp s fun i => f i ^ g i :=
  let ⟨_,ha,he⟩ := h
  ⟨_,ha.mul l,fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (he i) _⟩
theorem det (h : Exponential s f) (k : DoubleExp s g) :
    DoubleExp s (fun i => detLimit (f i) (g i)) :=
  ((h.dbl.pow h).mono fun i => Nat.factorial_le_pow (f i)).mul (k.pow h)
theorem scale (h : Small s f) : DoubleExp s (fun i => tower (f i)) :=
  ⟨_,⟨_,h,fun _ => le_rfl⟩,fun _ => le_rfl⟩
theorem bounded (h : DoubleExp s f) :
    ∃ p : Cost, ∀ i, f i ≤ tower (p.eval (s i)) ^ 2 := by
  obtain ⟨a,⟨b,⟨p,hp⟩,he⟩,hl⟩ := h
  refine ⟨p,fun i => (hl i).trans ?_⟩
  unfold tower
  exact (Nat.pow_le_pow_right (by decide) ((he i).trans
    (Nat.pow_le_pow_right (by decide) (hp i)))).trans (Nat.le_self_pow (by decide) _)
end DoubleExp


theorem magnitude_bound (P : SumR ℕ) :
    magnitude P ≤ P.length * 2 ^ weight P := by
  have hg (a : Term ℕ) (ha : a ∈ P) : a.1.natAbs ≤ 2 ^ weight P := by
    have he := wt_mem ha
    obtain ⟨z,l⟩ := a
    simp only [wt_pair,wt_int] at he
    exact (Nat.size_le.mp (by dsimp; omega)).le
  have he : ∀ l : SumR ℕ, (∀ a ∈ l, a.1.natAbs ≤ 2 ^ weight P) →
      magnitude l ≤ l.length * 2 ^ weight P := by
    intro l ht
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [mag_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih fun b hb => ht _ (List.mem_cons_of_mem _ hb)) (ht a (by simp))
  exact he P hg

def Sufficient (n m k l : ℕ) :=
  k ≤ l ∧ valueCeil n m + 1 ≤ tower k ^ 2 ∧
    4*inputCeil n m (4*tower k ^ 2) ≤ tower l ^ 2

theorem lengths {c : ι → Bits} {P : ι → SumR ℕ} {u : ι → ℕ}
    (hu : Works c u) (h : Works c P) :
    ∃ k l : ι → ℕ, Works c k ∧ Works c l ∧
      ∀ i, Sufficient (u i) (magnitude (P i)) (k i) (l i) := by
  let s := fun i => (c i).length
  have he : Exponential s (fun i => magnitude (P i)) :=
    ((Exponential.of_small h.length.bound).mul
      ((Exponential.const 2).pow h.size)).mono fun i => magnitude_bound _
  have hd := Exponential.nodes hu.bound
  have hr := (Exponential.row hu.bound he).dbl
  obtain ⟨p,hp⟩ := ((DoubleExp.det hd ((DoubleExp.const 1).add hr)).add
    (DoubleExp.const 2)).bounded
  have hs : Works c s := (Fast.self c).len
  have hk := hs.eval p
  have ht := (DoubleExp.const 4).mul ((DoubleExp.scale hk.bound).pow (Exponential.const 2))
  obtain ⟨q,hq⟩ := ((DoubleExp.const 4).mul ((DoubleExp.det hd (ht.add hr)).add
    (DoubleExp.const 1))).bounded
  refine ⟨_,_,hk,hk.add (hs.eval q),fun i => ⟨Nat.le_add_right ..,by have := hp i; exact this,?_⟩⟩
  exact (hq i).trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))) _)

end StrictReal
end OpenLoop
end
