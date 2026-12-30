module

public import OpenSwitch.Proofs.BlockCap
public import OpenSwitch.Proofs.SignProof

/-!
Bound each edge and the number of vertices and slots in the resulting polygon.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace PolyCircuit
variable {D E : ℚ} {M N : RatMat 2} {X Y : Vec 3}

variable {h : ℕ} {P : Preset m n h} {A : Table m 2} {i j k : Fin n} {s : Fin h}

variable {G : ℕ} {T H : ℚ}

def energyQ (G : ℕ) := 2*(G:ℚ)^2
def scaleCap (G : ℕ) (T : ℚ) := (G:ℚ)*(2*(T+energyQ G))

theorem total_nn (b : Fin m → LetterBlock) : 0 ≤ total b := by
  refine List.sum_nonneg ?_
  intro a h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact bulk_nn _

theorem energy_ge (hg : 1 < G) : (G:ℚ)^2 < energyQ G := by
  have hh : (1:ℚ) < G := by exact_mod_cast hg
  unfold energyQ; nlinarith

theorem energy_one (hg : 1 < G) : 1 < energyQ G := by
  have hh : (1:ℚ) < G := by exact_mod_cast hg
  exact lt_of_le_of_lt (one_le_pow₀ hh.le) (energy_ge hg)

theorem scale_one (hg : 1 < G) (ht : 0 ≤ T) : 1 ≤ scaleCap G T := by
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg.le) (by linarith [energy_one hg])

theorem edge_charge (hs : FixedSlots P) (hg : 1 < P.G) (he : P.E = energyQ P.G)
    (ht : total P.blocks ≤ T) (s : Fin h) :
    (factor P s)*(2*slotBoost P s 0 0) ≤ scaleCap P.G T := by
  let i := P.vertex s
  have hr : (1:ℚ) < P.G := by exact_mod_cast hg
  have hf : factor P s ≤ P.G := by
    rcases edge_compatible hs (prev_next i) with ⟨_,_,h₁,_⟩|⟨_,h₁⟩|⟨_,h₁⟩
    · exact h₁.le.trans hr.le
    · change (P.edge i).a ≤ _; rw [h₁]
    · change (P.edge i).a ≤ _; rw [h₁]
  have hh : 0 ≤ T := (total_nn _).trans ht
  have hp := energy_one hg
  have hu : slotBoost P s 0 0 ≤ T+energyQ P.G := by
    change chosen (P.edge i) _ _ _ ≤ _
    rcases List.mem_append.mp (edge_mem hs i) with h|h
    · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
      refine le_trans (bulk_single (B := P.blocks j) ?_)
        ((total_single _ j).trans (ht.trans (le_add_of_nonneg_right (by linarith))))
      simp only [letterEdges,List.mem_append,List.mem_singleton,List.mem_map] at hj
      rcases hj with (⟨B,hB,hq⟩|hq)|⟨B,hB,hq⟩
      · rw [← hq]; simp [chosen,commonEdge,choices,hB]
      · rw [hq]; cases P.alt s <;> simp [chosen,choices]
      · rw [← hq]; simp [chosen,commonEdge,choices,hB]
    · have hu : (P.E+P.E⁻¹)/2 ≤ T+energyQ P.G := by
        rw [he]
        linarith [inv_le_one_of_one_le₀ hp.le]
      simp only [amplificationEdges,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h <;> rw [h] <;> simpa [chosen,axisBoost] using hu
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℚ) ≤ 2))
    (by
      rcases edge_compatible hs (prev_next i) with ⟨_,_,h₁,_⟩|⟨_,h₁⟩|⟨_,h₁⟩ <;>
        change 0 ≤ (P.edge i).a <;> rw [h₁] <;> simp)).trans
    (mul_le_mul_of_nonneg_right hf (by have := energy_one hg; positivity))

theorem fixed_cap (ha : FixedData A P) (he : P.E = energyQ P.G) (ht : total P.blocks ≤ T) :
    Cap P (scaleCap P.G T) := by
  refine ⟨by exact_mod_cast scale_one ha.1 ((total_nn _).trans ht),he,?_⟩
  intro s
  exact_mod_cast edge_charge ha.2.2.2.1 ha.1 he ht s

def vertexBound (m : ℕ) := 2*(22*m+4)
def slotBound (m : ℕ) := 2*vertexBound m

theorem setup_count {b : Fin m → LetterBlock} (hb : ∀ i, blockSize (b i) ≤ 22)
    (G : ℕ) (E : ℚ) :
    let l := half b G E
    (l++l).length ≤ vertexBound m ∧
      (tagList (rebuilt l)).length ≤ slotBound m := by
  let l := half b G E
  have hh : (l++l).length ≤ vertexBound m := by
    rw [List.length_append,vertexBound]
    have ht : l.length ≤ 22*m+4 := half_short hb G E
    omega
  exact ⟨hh,(tag_length _).2.trans (Nat.mul_le_mul_left _ hh)⟩

end PolyCircuit
end OpenLoop
end
