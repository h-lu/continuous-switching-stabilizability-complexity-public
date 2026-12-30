module

public import OpenSwitch.Proofs.ReleaseBound

/-!
Choose the parameters of the sign circuit and bound its number of slots uniformly in the input.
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

variable {c R : ℚ} {e : ℕ}

theorem block_estimates (hd : 0 < D) (he : D < 1) (hs : ∀ i, PlanarSpectrum (A i) D)
    (hc : c ≠ 0) :
    let B := actualBlocks A D c
    let W := releaseBlocks A D (maxShear D c)
    total B ≤ total W ∧ gainSize 0 B ≤ highGain A D c := by
  obtain ⟨hp,hu,ht,_⟩ := spacing_spec (N := vertexBound (m+1)) (high_one A D c) hc
  obtain ⟨_,_,hx⟩ := shear_spec hd he hp hu ht
  obtain ⟨hl,hf⟩ := moving_bounds hd hx
  have hh := cover_pos (A := A) (b := selectedBlocks A) (fun i => (find_ok hd he (hs i)).1)
  have hy : maxShear D c ≠ 0 :=
    (div_pos (by positivity) (sub_pos.mpr he)).ne'
  have hk := (fee_ok (moving_ok hd he hy rfl)).1
  have hb : 0 < cover (releaseBlocks A D (maxShear D c)) := by
    rw [releaseBlocks,cover_app]
    exact mul_pos hh hk
  have hle : cover (releaseBlocks A D (maxShear D c)) ≤ cover (actualBlocks A D c) := by
    rw [actualBlocks,releaseBlocks,releaseBlocks,cover_app,cover_app]
    exact mul_le_mul_of_nonneg_left hf hh.le
  constructor
  · dsimp only [actualBlocks,releaseBlocks]
    rw [total_app,total_app]
    exact add_le_add_right hl _
  · dsimp only [highGain,gainSize]
    gcongr

def signPreset (A : Table m 2) (D c : ℚ) :=
  setup (actualBlocks A D c) (highGain A D c) (energyQ (highGain A D c))

def signCost (A : Table m 2) (D c : ℚ) := budget (signPreset A D c) (highCap A D c)

def signCircuit (A : Table m 2) (D c : ℚ) := signBuild (signPreset A D c) (signCost A D c)

theorem sign_data (hc : c ≠ 0) (hl : LetterList D R (release D c (smallStep A D c) A))
    (hs : Separated (release D c (smallStep A D c) A) (smallStep A D c) e) :
    SignData D R (release D c (smallStep A D c) A) (signPreset A D c) (vertexBound (m+1))
      (highCap A D c) (signCost A D c) (smallStep A D c) e := by
  have hb := blocks_ok hl.1 hl.2.1 (available hl) hc
  obtain ⟨ht,hg⟩ := block_estimates hl.1 hl.2.1 (available hl) hc
  have hi := fun i => (hb i).1
  obtain ⟨hk,hd⟩ := gain_bound _ hi hg
  have ha := setup_fixed hk (energy_ge hk) hi
  have hw : Cap (signPreset A D c) (highCap A D c) := fixed_cap ha rfl ht
  obtain ⟨hp,hu,_,hδ⟩ := spacing_spec (N := vertexBound (m+1)) (high_one A D c) hc
  have hh := cost_bounds (signPreset A D c) hw.one
  exact ⟨ha,repeats_setup _ _ _,hd,hw,(setup_count (fun i => (hb i).2) _ _).1,
    hh.2,hh.1,hl,hs,hp,hu,hδ⟩

theorem sign_count (hc : c ≠ 0) (hl : LetterList D R (release D c (smallStep A D c) A)) :
    let l := half (actualBlocks A D c) (highGain A D c) (energyQ (highGain A D c))
    (tagList (rebuilt l)).length ≤ slotBound (m+1) :=
  (setup_count (fun i => (blocks_ok hl.1 hl.2.1 (available hl) hc i).2) _ _).2

end PolyCircuit
end OpenLoop
end
