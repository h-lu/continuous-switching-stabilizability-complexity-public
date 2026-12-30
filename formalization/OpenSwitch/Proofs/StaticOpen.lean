module

public import OpenSwitch.Proofs.HurwitzPolynomial

/-!
Describe strictly stable weights by an open region whose boundary is controlled by one
polynomial.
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
def measureDeg (d : ℕ) := (d ^ 2 + 1) * resDegree d d
def frontierPoly (L : Family m d) (p : Vec m) :=
  ∏ j : Fin (d^2+1), hurTest (mix L p) j.val

def box (x : Vec n) := ∀ i, 0 < x i ∧ x i < 1
def stableSet (L : Family m d) : Set (Vec m) := {p | box p ∧ Hurwitz (mix L p)}
def domainOf (f : Vec n → ℝ) : Set (Vec n) := {x | box x ∧ f x ≠ 0}
def Region (f : Vec n → ℝ) (V : Set (Vec n)) :=
  IsOpen V ∧ V ⊆ domainOf f ∧ IsOpen (domainOf f \ V)

theorem box_open : IsOpen {x : Vec n | box x} := by
  simp only [box,ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
theorem open_domain {f : Vec n → ℝ} (h : Continuous f) : IsOpen (domainOf f) :=
  box_open.inter (isOpen_ne_fun h continuous_const)

theorem regular_mix (L : Family m d) (i j : Fin d) :
    Regular 1 (fun p => mix L p i j) := by
  simp only [mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Regular.sum fun k => (Regular.coord k).scale _

theorem regular_char (L : Family m d) (u : ℝ) :
    Regular d (fun p => characteristic (mix L p) u) := by
  have he := Regular.det (d:=1) (M:=fun p => Matrix.scalar (Fin d) u - mix L p)
    fun i j => (Regular.const _).sub (regular_mix L i j)
  simpa only [Nat.mul_one,characteristic] using he

theorem regular_test (L : Family m d) (j : ℕ) :
    Regular (measureDeg d) (fun p => hurTest (mix L p) j) := by
  refine Regular.take (F:=fun p => sumTest (mix L p)) ?_ _ _
  intro t
  exact Regular.eliminate (F:=fun p => characteristic (mix L p))
    (G:=fun p u => characteristic (mix L p) (t-u))
    (regular_char L) (fun u => regular_char L (t-u)) _

theorem regular_frontier (L : Family m d) :
    Regular ((d^2+1)*measureDeg d) (frontierPoly L) := by
  have h := Regular.prod (F:=fun p (j : Fin (d^2+1)) => hurTest (mix L p) j)
    (fun j => regular_test L j)
  rwa [Fintype.card_fin] at h

theorem stable_iff (L : Family m d) (p : Vec m) :
    Hurwitz (mix L p) ↔ ∀ j : Fin (d^2+1), 0 < hurTest (mix L p) j :=
  (hurTest_iff _).trans ⟨fun h j => h _ (Nat.le_of_lt_succ j.isLt),
    fun h _ he => h ⟨_,Nat.lt_succ_of_le he⟩⟩

theorem open_stable (L : Family m d) : IsOpen {p | Hurwitz (mix L p)} := by
  simp_rw [stable_iff,ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (regular_test L j).1

theorem stable_region (L : Family m d) : Region (frontierPoly L) (stableSet L) := by
  refine ⟨box_open.inter (open_stable L),?_,?_⟩
  · intro x hx
    exact ⟨hx.1,(Finset.prod_pos (fun j _ => (stable_iff L x).mp hx.2 j)).ne'⟩
  · let U := {x | ∃ j : Fin (d^2+1), hurTest (mix L x) j < 0}
    have hu : IsOpen U := by
      simp only [U,ofPred_exists]
      exact isOpen_iUnion fun j => isOpen_lt (regular_test L j).1 continuous_const
    have he : domainOf (frontierPoly L) \ stableSet L = domainOf (frontierPoly L) ∩ U := by
      ext x
      constructor
      · rintro ⟨hx,hh⟩
        have hn : ¬ Hurwitz (mix L x) := fun e => hh ⟨hx.1,e⟩
        rw [stable_iff] at hn
        push Not at hn
        obtain ⟨j,hj⟩ := hn
        have hd : hurTest (mix L x) j ≠ 0 := fun e => hx.2 (Finset.prod_eq_zero
          (Finset.mem_univ j) e)
        exact ⟨hx,j,lt_of_le_of_ne hj hd⟩
      · rintro ⟨hx,j,hj⟩
        exact ⟨hx,fun h => hj.not_ge ((stable_iff L x).mp h.2 j).le⟩
    rw [he]
    exact (open_domain (regular_frontier L).1).inter hu

end Decision
end OpenLoop
end
