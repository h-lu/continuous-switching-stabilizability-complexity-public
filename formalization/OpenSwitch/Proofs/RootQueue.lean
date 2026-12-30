module

public import OpenSwitch.Proofs.Suspects

/-!
Bisect the retained intervals while preserving coverage of every real root in the unit
interval.

The two endpoint signs of the polynomial alone can miss an even-multiplicity root. The queue
also tests higher derivatives. Every interval retained by the filter contains a zero of one of
these nonconstant derivatives or of the original polynomial, which yields the bound in
QueueBound.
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


def halves (d : ℕ) (f : ℝ → ℝ) (h x : ℚ) :=
  [x,x+h].filter (fun t => decide (suspect d f t h))

def queue (d : ℕ) (f : ℝ → ℝ) : ℕ → List ℚ
  | 0 => [0]
  | j+1 => (queue d f j).flatMap (halves d f (mesh (j+1)))

variable {f : ℝ → ℝ} {x h t : ℚ}
theorem halves_mem : t ∈ halves d f h x ↔ (t = x ∨ t = x+h) ∧ suspect d f t h := by
  simp [halves]

theorem split_interval (hh : 0 < h) {l : List ℚ}
    (hp : l.Pairwise (fun u v => u+2*h ≤ v)) :
    (l.flatMap (halves d f h)).Pairwise (fun u v => u+h ≤ v) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at hp
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨List.Pairwise.filter _ (by simp),ih hp.2,?_⟩
    intro y hy z hz
    obtain ⟨u,hu,hz⟩ := List.mem_flatMap.mp hz
    have he := hp.1 _ hu
    rcases (halves_mem.mp hy).1 with rfl|rfl <;>
      rcases (halves_mem.mp hz).1 with rfl|rfl <;> linarith

theorem queue_separated (d : ℕ) (f : ℝ → ℝ) (j : ℕ) :
    (queue d f j).Pairwise (fun u v => u+mesh j ≤ v) := by
  induction j with
  | zero => simp [queue]
  | succ j ih =>
    rw [queue]
    apply split_interval (mesh_pos _)
    simpa only [mesh_half]

theorem queue_cover (hf : Line d f) (hn : ∃ t, f t ≠ 0) {z : ℝ}
    (hz : z ∈ Icc (0:ℝ) 1) (he : f z = 0) (j : ℕ) :
    ∃ x ∈ queue d f j, z ∈ Icc (x:ℝ) (↑x + ↑(mesh j)) := by
  induction j with
  | zero => exact ⟨0,by simp [queue],by simpa [mesh] using hz⟩
  | succ j ih =>
    obtain ⟨x,hx,hz⟩ := ih
    rw [queue]
    let h := mesh (j+1)
    have hh : 0 < h := mesh_pos _
    have hg : (2:ℝ)*(h:ℝ) = (mesh j:ℝ) := by exact_mod_cast mesh_half j
    by_cases ha : z ≤ (x:ℝ) + ↑h
    · have hzi := show z ∈ Icc (x:ℝ) (↑x+↑h) from ⟨hz.1,ha⟩
      exact ⟨x,List.mem_flatMap.mpr ⟨x,hx,halves_mem.mpr ⟨.inl rfl,
        suspect_of_root hf hn hh hzi he⟩⟩,hzi⟩
    · have hzi : z ∈ Icc ((x+h:ℚ):ℝ) (↑(x+h:ℚ)+↑h) := by
        rw [Rat.cast_add]
        constructor <;> linarith [hz.2]
      exact ⟨x+h,List.mem_flatMap.mpr ⟨x,hx,halves_mem.mpr ⟨.inr rfl,
        suspect_of_root hf hn hh hzi he⟩⟩,hzi⟩

end Decision
end OpenLoop
end
