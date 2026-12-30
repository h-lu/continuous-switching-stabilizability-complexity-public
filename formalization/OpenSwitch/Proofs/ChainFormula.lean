module

public import OpenSwitch.Proofs.VanishingChain
public import OpenSwitch.Proofs.RealSyntax

/-!
Express the complex annihilating product by real equations for its consecutive entries.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace ExactReal
open Timed


abbrev ArrayR (d : ℕ) := Fin d → Fin d → ExprR
def matrixVal (x : ℕ → ℝ) (E : ArrayR d) : Mat d :=
  Matrix.of fun i j => valueR x (E i j)

def rootR (h : ℕ) := slot 2 h 0 0
def rootI (h : ℕ) := slot 3 h 0 0
def cellR (h i j : ℕ) := slot 4 h i j
def cellI (h i j : ℕ) := slot 5 h i j

def rootsVal (x : ℕ → ℝ) (h : ℕ) : ℂ := ⟨x (position 2 h 0 0),x (position 3 h 0 0)⟩
def cellsVal (d : ℕ) (x : ℕ → ℝ) (h : ℕ) : CMat d :=
  Matrix.of fun i j => ⟨x (position 4 h i j),x (position 5 h i j)⟩

def productR (E : ArrayR d) (h : ℕ) (i j : Fin d) :=
  total fun k => (E i k).mul (cellR h k j)
def productI (E : ArrayR d) (h : ℕ) (i j : Fin d) :=
  total fun k => (E i k).mul (cellI h k j)
def advanceR (E : ArrayR d) (h : ℕ) (i j : Fin d) :=
  subtract (productR E h i j) (subtract ((rootR h).mul (cellR h i j)) ((rootI h).mul (cellI h i j)))
def advanceI (E : ArrayR d) (h : ℕ) (i j : Fin d) :=
  subtract (productI E h i j)
    (.add ((rootR h).mul (cellI h i j)) ((rootI h).mul (cellR h i j)))

def transition (E : ArrayR d) (h : ℕ) (i j : Fin d) : FormR :=
  .conj (.eq (cellR (h+1) i j) (advanceR E h i j))
    (.eq (cellI (h+1) i j) (advanceI E h i j))
def initialCell (i j : ℕ) : FormR :=
  .conj (.eq (cellR 0 i j) (.integer (if i = j then 1 else 0))) (.eq (cellI 0 i j) (.integer 0))
def terminalCell (d i j : ℕ) : FormR :=
  .conj (.eq (cellR d i j) (.integer 0)) (.eq (cellI d i j) (.integer 0))
def chainForm (E : ArrayR d) : FormR :=
  .conj (every fun i : Fin d => every fun j : Fin d => initialCell i j)
    (.conj (every fun i : Fin d => every fun j : Fin d => terminalCell d i j)
      (every fun h : Fin d => .conj (.lt (rootR h) (.integer 0))
        (every fun i => every fun j => transition E h i j)))

theorem transition_iff (E : ArrayR d) (x : ℕ → ℝ) (h : ℕ) (i j : Fin d) :
    holdsR x (transition E h i j) ↔
      cellsVal d x (h+1) i j =
      (complexify (matrixVal x E) * cellsVal d x h - (rootsVal x h) • cellsVal d x h) i j := by
  rw [Complex.ext_iff]
  simp [transition,holdsR,advanceR,advanceI,productR,productI,cellR,cellI,rootR,rootI,
    slot,valueR,Matrix.mul_apply,complexify,cellsVal,rootsVal,matrixVal,Complex.re_sum,Complex.im_sum]

theorem initial_iff (x : ℕ → ℝ) (i j : Fin d) :
    holdsR x (initialCell i j) ↔ cellsVal d x 0 i j = (1 : CMat d) i j := by
  rw [Complex.ext_iff,Matrix.one_apply]
  by_cases he : i = j <;>
    simp [initialCell,holdsR,valueR,slot,cellsVal,cellR,cellI,← Fin.ext_iff,he]

theorem terminal_iff (x : ℕ → ℝ) (i j : Fin d) :
    holdsR x (terminalCell d i j) ↔ cellsVal d x d i j = (0 : CMat d) i j := by
  rw [Complex.ext_iff]
  simp [terminalCell,holdsR,valueR,slot,cellsVal,cellR,cellI]

theorem chainForm_iff (E : ArrayR d) (x : ℕ → ℝ) :
    holdsR x (chainForm E) ↔ Chain (matrixVal x E) (rootsVal x) (cellsVal d x) := by
  simp only [chainForm,holdsR,holds_every,initial_iff,terminal_iff,transition_iff,Chain]
  simp only [rootR,slot,valueR,Int.cast_zero,Matrix.ext_iff]
  rfl

end ExactReal
end OpenLoop
end
