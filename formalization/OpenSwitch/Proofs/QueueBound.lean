module

public import OpenSwitch.Proofs.RootQueue

/-!
Control the number and bit lengths of dyadic intervals retained at each subdivision depth.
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


theorem intervals_count {h : ℚ} (hh : 0 < h) {l : List ℚ} (S : Finset ℝ)
    (hp : l.Pairwise (fun u v => u+h ≤ v))
    (hs : ∀ x ∈ l, ∃ z ∈ S, z ∈ Icc (x:ℝ) (↑x+↑h)) :
    l.length ≤ 2*S.card := by
  induction l using List.twoStepInduction generalizing S with
  | nil => simp
  | singleton x =>
    obtain ⟨z,hz,_⟩ := hs x (by simp)
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨z,hz⟩)
    simp; omega
  | cons_cons x y l ih _ =>
    obtain ⟨z,hz,hz'⟩ := hs x (by simp)
    rw [List.pairwise_cons,List.pairwise_cons] at hp
    have ha : (x:ℝ)+↑h ≤ (y:ℝ) := by exact_mod_cast hp.1 y (by simp)
    have hb : ∀ t ∈ l, ∃ u ∈ S.erase z, u ∈ Icc (t:ℝ) (↑t+↑h) := by
      intro t ht
      obtain ⟨u,hu,hu'⟩ := hs t (by simp [ht])
      have he : (y:ℝ)+↑h ≤ (t:ℝ) := by exact_mod_cast hp.2.1 t ht
      have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
      have hne : u ≠ z := by linarith [hz'.2,hu'.1]
      exact ⟨u,Finset.mem_erase.mpr ⟨hne,hu⟩,hu'⟩
    have he := ih _ hp.2.2 hb
    rw [Finset.card_erase_of_mem hz] at he
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨z,hz⟩)
    simp; omega

variable {f : ℝ → ℝ}
theorem queue_length (hf : Line d f) (j : ℕ) :
    (queue d f j).length ≤ 1 + 2*((d+1)*d) := by
  cases j with
  | zero => simp [queue]
  | succ j =>
    obtain ⟨p,hp,he⟩ := hf
    have hs : ∀ x ∈ queue d f (j+1), ∃ z ∈ criticalRoots d p,
        z ∈ Icc (x:ℝ) (↑x+↑(mesh (j+1))) := by
      intro x hx
      rw [queue] at hx
      obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hx
      exact root_of_suspect hp he (mesh_pos _) (halves_mem.mp hu).2
    have h := intervals_count (mesh_pos _) _ (queue_separated d f _) hs
    have := critical_bound hp
    omega

theorem mesh_height (j : ℕ) : bitHeight (mesh j) ≤ 1 + j*bitHeight (1/2) := by
  induction j with
  | zero => simp [mesh,bitHeight]
  | succ j ih =>
    rw [show mesh (j+1) = mesh j * (1/2) from pow_succ _ _,Nat.succ_mul]
    exact (height_mul ..).trans (by omega)

def queueHeight (j : ℕ) := 1 + j*(1+j*bitHeight (1/2)+1)
theorem queue_height {j : ℕ} {x : ℚ} (hx : x ∈ queue d f j) :
    bitHeight x ≤ queueHeight j := by
  induction j generalizing x with
  | zero => simp [queue] at hx; simp [hx,bitHeight,queueHeight]
  | succ j ih =>
    rw [queue] at hx
    obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp hx
    have h := ih ht
    have hu : queueHeight j + (1+(j+1)*bitHeight (1/2)+1) ≤ queueHeight (j+1) := by
      unfold queueHeight
      rw [Nat.succ_mul _ (1+_+1),← Nat.add_assoc 1 (j*_) _]
      gcongr
      omega
    rcases (halves_mem.mp he).1 with rfl|rfl
    · omega
    · have := height_add t (mesh (j+1))
      have := mesh_height (j+1)
      omega

def queueSize (d j : ℕ) := (1+2*((d+1)*d)) * (2*(7+3*queueHeight j)+1)
theorem queue_size (hf : Line d f) {j m : ℕ} (hj : j ≤ m) :
    weight (queue d f j) ≤ queueSize d m := by
  refine (wt_bound (m:=7+3*queueHeight m) ?_).trans (Nat.mul_le_mul_right _ (queue_length hf _))
  intro x hx
  refine (ratWeight _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((queue_height hx).trans ?_)) _)
  unfold queueHeight; gcongr

end Decision
end OpenLoop
end
