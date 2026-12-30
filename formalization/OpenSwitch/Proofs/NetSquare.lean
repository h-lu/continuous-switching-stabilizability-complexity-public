module

public import OpenSwitch.Proofs.NetTime
public import OpenSwitch.Proofs.Sparse

/-!
Turn a finite quadratic constraint system into one nonnegative quartic and bound its variable
indices.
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


def support (N : Net) := (N.flatten.map Prod.snd).flatten
def number (N : Net) (i : Address) := (support N).idxOf i
def quartic (N : Net) := N.flatMap fun P => sqR (revar (number N) P)
def arity (N : Net) := (support N).length + 1

theorem val_net (x : ℕ → ℝ) (N : Net) :
    val (quartic N) x = (N.map fun P => val P (x ∘ number N) ^ 2).sum := by
  simp [quartic,val_flatMap]

theorem zero_sq {α : Type} (l : List α) (f : α → ℝ) :
    (l.map fun a => f a ^ 2).sum = 0 ↔ ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hn : 0 ≤ (l.map fun a => f a ^ 2).sum := List.sum_nonneg fun x hx => by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      positivity
    rw [List.map_cons,List.sum_cons,add_eq_zero_iff_of_nonneg (sq_nonneg _) hn,ih]
    simp

theorem solve_net (N : Net) : (∃ x, val (quartic N) x = 0) ↔ ∃ x, Meets N x := by
  simp only [val_net,zero_sq]
  constructor
  · exact fun ⟨x,h⟩ => ⟨x ∘ number N,h⟩
  · rintro ⟨x,h⟩
    let y i := x ((support N).getD i (0,[]))
    refine ⟨y,fun P hp => (agree _ ?_).trans (h _ hp)⟩
    intro t ht i hi
    have e : i ∈ support N :=
      List.mem_flatten.mpr ⟨t.2,List.mem_map.mpr
        ⟨t,List.mem_flatten.mpr ⟨P,hp,ht⟩,rfl⟩,hi⟩
    have hn := List.idxOf_lt_length_iff.mpr e
    simp only [Function.comp_apply,y,number,List.getD_eq_getElem _ _ hn,List.getElem_idxOf hn]

theorem degree_net (N : Net) (h : Quadratic N) : Low 4 (quartic N) := by
  intro t ht
  obtain ⟨P,hP,ht⟩ := List.mem_flatMap.mp ht
  have H := (h P hP).revar (number N)
  exact (H.prod H) t ht

theorem support_net (N : Net) : Supported (arity N) (quartic N) := by
  intro t ht
  obtain ⟨P,hP,ht⟩ := List.mem_flatMap.mp ht
  have H : Supported (arity N) (revar (number N) P) := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    intro i hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.lt_succ_of_le List.idxOf_le_length
  exact (H.prod H) t ht

theorem positive_net (N : Net) (x : ℕ → ℝ) : 0 ≤ val (quartic N) x := by
  rw [val_net]
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  positivity

end StrictReal
end OpenLoop
end
