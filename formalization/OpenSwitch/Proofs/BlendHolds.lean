module

public import OpenSwitch.Proofs.GapModes
public import OpenSwitch.Proofs.VariableRow

/-!
Vary the convex weights of a fixed schedule continuously to obtain zero gain without changing
durations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Hold

variable {A : Mat d} {L : Family m d} {c : Timing} {w : Word d} {θ b : ℝ} {u f : Vec d}

def blend (A : Mat d) (w : Word d) (θ : ℝ) : Word d :=
  w.map fun p => (p.1,(1-θ) • p.2 + θ • A)

theorem blend_legal (hw : Legal L .hull c w) (ha : Allowed L .hull A)
    (ht : θ ∈ Icc (0:ℝ) 1) : Legal L .hull c (blend A w θ) := by
  intro a h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact ⟨(hw p hp).1,(convex_hull L) (hw p hp).2 ha (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 θ)⟩

theorem continuous_blend (A : Mat d) (w : Word d) :
    Continuous (fun θ => endpoint (blend A w θ)) := by
  induction w with
  | nil => exact continuous_const
  | cons p w ih =>
    simp only [blend,List.map_cons,endpoint_cons] at *
    exact ih.mul (continuous_matrix_exp.comp (show Continuous (fun θ : ℝ =>
      p.1 • ((1-θ) • p.2 + θ • A)) by fun_prop))

@[simp] theorem blend_zero (A : Mat d) (w : Word d) : blend A w 0 = w := by simp [blend]

@[simp] theorem blend_elapsed (A : Mat d) (w : Word d) (θ : ℝ) :
    elapsed (blend A w θ) = elapsed w := by simp [elapsed,blend,Function.comp_def]

theorem blend_one (h : gain f 1 u = 1) (hw : Legal L .hull c w) :
    gain f (endpoint (blend (back b u f) w 1)) u = 1 := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    obtain ⟨ha,hh⟩ := legal_cons.mp hw
    have he (X : Mat d) : gain f (X * flow (back b u f) a.1) u = gain f X u := by
      have ht := gain_back h b ha.1.1.le X 1
      rw [mul_one,mul_one,h,mul_one] at ht
      rw [ht]; ring
    rw [show blend (back b u f) (a::w) 1 = (a.1,back b u f)::blend (back b u f) w 1 by simp [blend],
      endpoint_cons]
    exact (he _).trans (ih hh)

theorem blend_zero_gain (h : gain f 1 u = 1) (hw : Legal L .hull c w)
    (ha : Allowed L .hull (back b u f)) (ht : 0 < elapsed w) (hg : gain f (endpoint w) u < 0) :
    ∃ z, Legal L .hull c z ∧ 0 < elapsed z ∧ gain f (endpoint z) u = 0 := by
  have hc := (continuous_gain f u).comp (continuous_blend (back b u f) w)
  have hz : (0:ℝ) ∈ Icc (gain f (endpoint (blend (back b u f) w 0)) u)
      (gain f (endpoint (blend (back b u f) w 1)) u) := by
    rw [blend_zero,blend_one h hw]; exact ⟨hg.le,zero_le_one⟩
  obtain ⟨θ,hθ,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hz
  exact ⟨_,blend_legal hw ha hθ,by rwa [blend_elapsed],he⟩

end Hold

end OpenLoop
end
