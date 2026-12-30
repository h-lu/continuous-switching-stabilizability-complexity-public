module

public import OpenSwitch.Proofs.DetTime
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
Track the degree of polynomial restrictions to affine lines through sums, products and
determinants.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Decision
open Timed


open Polynomial

abbrev Uni := Polynomial ℝ

def Line (d : ℕ) (f : ℝ → ℝ) := ∃ p : Uni, p.natDegree ≤ d ∧ ∀ x, p.eval x = f x
def Regular (d : ℕ) (f : Vec n → ℝ) := Continuous f ∧
  ∀ x v : Vec n, Line d (fun t => f (x + t • v))

namespace Line
variable {f g : ℝ → ℝ} {α : Type}
theorem eq (h : Line d f) (e : ∀ t, f t = g t) : Line d g := funext e ▸ h
theorem weaken (h : Line d f) (l : d ≤ m) : Line m f :=
  let ⟨p,hp,he⟩ := h
  ⟨p,hp.trans l,he⟩
theorem const (x : ℝ) : Line d fun _ => x := ⟨C x,by simp,by simp⟩
theorem id : Line 1 (fun t => t) := ⟨X,by simp,by simp⟩
theorem add (h : Line d f) (k : Line d g) : Line d fun t => f t + g t :=
  let ⟨p,hp,he⟩ := h
  let ⟨q,hq,hh⟩ := k
  ⟨p+q,(natDegree_add_le ..).trans (max_le hp hq),by simp [he,hh]⟩
theorem neg (h : Line d f) : Line d fun t => -f t :=
  let ⟨p,hp,he⟩ := h
  ⟨-p,by simpa using hp,by simp [he]⟩
theorem sub (h : Line d f) (k : Line d g) : Line d fun t => f t - g t :=
  (h.add k.neg).eq fun _ => (sub_eq_add_neg ..).symm
theorem mul (h : Line d f) (k : Line m g) : Line (d+m) fun t => f t * g t :=
  let ⟨p,hp,he⟩ := h
  let ⟨q,hq,hh⟩ := k
  ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),by simp [he,hh]⟩
theorem scale (h : Line d f) (a : ℝ) : Line d (fun t => f t * a) := h.mul (const (d:=0) _)
theorem div (h : Line d f) (a : ℝ) : Line d (fun t => f t / a) := by
  simpa only [div_eq_mul_inv] using h.scale a⁻¹
theorem affine (x v : ℝ) : Line 1 (fun t => x + t*v) := (const x).add (id.scale v)
theorem sum [Fintype α] {F : ℝ → α → ℝ} (h : ∀ i, Line d (fun t => F t i)) :
    Line d fun t => ∑ i, F t i := by
  choose p hp he using h
  refine ⟨∑ i, p i,natDegree_sum_le_of_forall_le _ _ (fun i _ => hp i),fun t => ?_⟩
  simp [eval_finsetSum,he]
theorem prod [Fintype α] {F : ℝ → α → ℝ} (h : ∀ i, Line d (fun t => F t i)) :
    Line (Fintype.card α*d) fun t => ∏ i, F t i := by
  choose p hp he using h
  refine ⟨∏ i, p i,(natDegree_prod_le ..).trans ?_,fun t => by simp [eval_prod,he]⟩
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (p i).natDegree) d (fun i _ => hp i)
theorem det {M : ℝ → Mat n} (h : ∀ i j, Line d (fun t => M t i j)) :
    Line (n*d) fun t => (M t).det := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ
  have hp := prod (F:=fun t i => M t (σ i) i) (fun i => h _ _)
  rw [Fintype.card_fin] at hp
  exact (hp.scale _).eq fun _ => mul_comm ..
end Line

namespace Regular
variable {f g : Vec n → ℝ} {α : Type}
theorem eq (h : Regular d f) (e : ∀ x, f x = g x) : Regular d g := funext e ▸ h
theorem weaken (h : Regular d f) (l : d ≤ m) : Regular m f :=
  ⟨h.1,fun x v => (h.2 x v).weaken l⟩
theorem const (x : ℝ) : Regular d fun _ : Vec n => x :=
  ⟨continuous_const,fun _ _ => Line.const _⟩
theorem coord (i : Fin n) : Regular 1 (fun x : Vec n => x i) :=
  ⟨continuous_apply _,fun x v => Line.affine (x i) (v i)⟩
theorem add (h : Regular d f) (k : Regular d g) : Regular d fun t => f t + g t :=
  ⟨h.1.add k.1,fun x v => (h.2 x v).add (k.2 x v)⟩
theorem sub (h : Regular d f) (k : Regular d g) : Regular d fun t => f t - g t :=
  ⟨h.1.sub k.1,fun x v => (h.2 x v).sub (k.2 x v)⟩
theorem mul (h : Regular d f) (k : Regular m g) : Regular (d+m) fun t => f t * g t :=
  ⟨h.1.mul k.1,fun x v => (h.2 x v).mul (k.2 x v)⟩
theorem scale (h : Regular d f) (a : ℝ) : Regular d fun t => f t * a :=
  ⟨h.1.mul continuous_const,fun x v => (h.2 x v).scale a⟩
theorem div (h : Regular d f) (a : ℝ) : Regular d fun t => f t / a :=
  ⟨h.1.div_const _,fun x v => (h.2 x v).div a⟩
theorem sum [Fintype α] {F : Vec n → α → ℝ} (h : ∀ i, Regular d (fun t => F t i)) :
    Regular d fun t => ∑ i, F t i :=
  ⟨continuous_finsetSum _ fun i _ => (h i).1,fun x v => Line.sum (fun i => (h i).2 x v)⟩
theorem prod [Fintype α] {F : Vec n → α → ℝ} (h : ∀ i, Regular d (fun t => F t i)) :
    Regular (Fintype.card α*d) fun t => ∏ i, F t i :=
  ⟨continuous_finsetProd _ fun i _ => (h i).1,fun x v => Line.prod (fun i => (h i).2 x v)⟩
theorem det {M : Vec n → Mat m} (h : ∀ i j, Regular d (fun t => M t i j)) :
    Regular (m*d) fun t => (M t).det := by
  refine ⟨?_,fun x v => Line.det (M:=fun t => M (x+t • v)) fun i j => (h i j).2 x v⟩
  simp only [Matrix.det_apply']
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => (h (σ i) i).1)
end Regular

end Decision
end OpenLoop
end
