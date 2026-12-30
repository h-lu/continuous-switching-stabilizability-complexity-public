module

public import OpenSwitch.Proofs.CoefficientTime

/-!
Evaluate the resultant by a determinant, with uniform degree bounds and exact computation.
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
def idx (d j : ℕ) := if j < d then j else j-d
def eliminantMat (d : ℕ) (f g : ℝ → ℝ) : Mat (d+d) := Matrix.of fun i j =>
  let k := idx d j
  if k ≤ i.val ∧ i.val ≤ k+d then
    if j.val < d then takeCoeff d g (i.val-k) else takeCoeff d f (i.val-k)
  else 0

def eliminant (d : ℕ) (f g : ℝ → ℝ) := (eliminantMat d f g).det
def resDegree (d b : ℕ) := (d+d)*((d+1)*b)

theorem eliminant_eq {p q : Uni} {f g : ℝ → ℝ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hf : ∀ x, p.eval x = f x) (hg : ∀ x, q.eval x = g x) :
    eliminant d f g = resultant p q d d := by
  rw [eliminant,resultant,← show (fun x => p.eval x) = f from funext hf,
    ← show (fun x => q.eval x) = g from funext hg]
  apply congrArg Matrix.det
  ext i j
  cases j using Fin.addCases with
  | left j =>
    simp [eliminantMat,idx,sylvester,j.isLt,extract_coeff hq]
  | right j =>
    rw [sylvester,Matrix.of_apply,Fin.addCases_right]
    simp [eliminantMat,idx,extract_coeff hp]

theorem Line.eliminate {F G : ℝ → ℝ → ℝ} (h : ∀ t, Line d (fun x => F x t))
    (k : ∀ t, Line d (fun x => G x t)) (m : ℕ) :
    Line (resDegree m d) (fun x => eliminant m (F x) (G x)) := by
  refine Line.det (M:=fun x => eliminantMat m (F x) (G x)) ?_
  intro i j
  simp only [eliminantMat,Matrix.of_apply]
  split_ifs
  · exact Line.take (F:=G) k _ _
  · exact Line.take (F:=F) h _ _
  · exact Line.const _

theorem Regular.eliminate {F G : Vec n → ℝ → ℝ} (h : ∀ t, Regular d (fun x => F x t))
    (k : ∀ t, Regular d (fun x => G x t)) (m : ℕ) :
    Regular (resDegree m d) (fun x => eliminant m (F x) (G x)) := by
  refine Regular.det (M:=fun x => eliminantMat m (F x) (G x)) ?_
  intro i j
  simp only [eliminantMat,Matrix.of_apply]
  split_ifs
  · exact Regular.take (F:=G) k _ _
  · exact Regular.take (F:=F) h _ _
  · exact Regular.const _

variable {ι : Type} {c : ι → Bits} {u : ι → ℕ} {F G : ι → ℝ → ℝ}

def Evaluates (c : ι → Bits) (F : ι → ℝ → ℝ) :=
  ∀ {κ : Type} {d : κ → Bits} (r : κ → ι) (x : κ → ℝ),
    Fast d (fun i => c (r i)) → Known d x → Known d (fun i => F (r i) (x i))

theorem Evaluates.along {κ : Type} {d : κ → Bits} (h : Evaluates c F) (r : κ → ι)
    (hd : Fast d (fun i => c (r i))) : Evaluates d fun i => F (r i) :=
  fun s x he hx => h (r ∘ s) x (he.trans (hd.sub s)) hx

theorem Known.eliminate (h : Works c u) (f : Evaluates c F) (g : Evaluates c G) :
    Known c fun i => eliminant (u i) (F i) (G i) := by
  refine Known.det (M:=fun i => eliminantMat (u i) (F i) (G i)) (h.add h) ?_
  intro κ d r i j hd hi hj
  have hh := h.along r hd
  have hk := (hj.lt hh).ite hj (hj.minus hh)
  exact Known.ite ((hk.le hi).and (hi.le (hk.add hh)))
    (Known.ite (hj.lt hh) (Known.take hh (hi.minus hk) (g.along r hd))
      (Known.take hh (hi.minus hk) (f.along r hd))) Known.zero

theorem resDegree_time {b : ι → ℕ} (h : Works c u) (k : Works c b) :
    Works c fun i => resDegree (u i) (b i) := (h.add h).mul (h.succ.mul k)

end Decision
end OpenLoop
end
