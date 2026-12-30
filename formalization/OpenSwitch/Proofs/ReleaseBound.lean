module

public import OpenSwitch.Proofs.SetupCap

/-!
Choose uniform bounds for the moving blocks and a scale for the release construction.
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

variable {c δ x y : ℚ}

def maxShear (D c : ℚ) := (|c|+1)/(1-D)
def actualShear (D c δ : ℚ) := (c+D*δ)/(D-1)
def spacing (H : ℚ) (N : ℕ) (c : ℚ) := (2+2/|c|+24*distortion H N)⁻¹

theorem spacing_spec {H : ℚ} {N : ℕ} (hh : 1 ≤ H) (hc : c ≠ 0) :
    let δ := spacing H N c
    0 < δ ∧ δ ≤ 1/2 ∧ δ < |c| ∧ 24*(δ:ℝ)*(distortion H N:ℝ) ≤ 1 := by
  have ht := distortion_one hh N
  have h₁ := abs_pos.mpr hc
  have h₂ : 0 < 2/|c| := by positivity
  have h₃ : 0 < 2+2/|c|+24*distortion H N := by linarith
  dsimp only [spacing]
  refine ⟨inv_pos.mpr h₃,by rw [← one_div,div_le_div_iff₀ h₃ (by norm_num)]; linarith,?_,?_⟩
  · rw [inv_lt_comm₀ h₃ h₁,← one_div]
    linarith [show 1/|c| ≤ 2/|c| by gcongr; norm_num]
  · suffices 24*(2+2/|c|+24*distortion H N)⁻¹*distortion H N ≤ 1 by exact_mod_cast this
    rw [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ h₃]
    linarith

theorem shear_spec (hd : 0 < D) (he : D < 1) (hp : 0 < δ) (hu : δ ≤ 1/2) (hc : δ < |c|) :
    actualShear D c δ ≠ 0 ∧ actualShear D c δ * (D-1) = c+D*δ ∧
    (actualShear D c δ)^2 ≤ (maxShear D c)^2 := by
  have hne := sub_ne_zero.mpr he.ne
  have ht : D*δ < δ := mul_lt_of_lt_one_left hp he
  refine ⟨div_ne_zero ?_ hne,div_mul_cancel₀ _ hne,?_⟩
  · intro hh
    have hh' : c=-(D*δ) := by linarith
    rw [hh',abs_neg,abs_of_pos (mul_pos hd hp)] at hc
    linarith
  rw [← sq_abs (actualShear _ _ _),actualShear,abs_div,abs_of_neg (sub_neg.mpr he),neg_sub,maxShear]
  have h₁ := sub_pos.mpr he
  have h₂ := abs_add_le c (D*δ)
  rw [abs_of_pos (mul_pos hd hp)] at h₂
  gcongr
  linarith

def releaseBlocks (A : Table m 2) (D t : ℚ) :=
  appendMode (selectedBlocks A) (moving D t)
def highGain (A : Table m 2) (D c : ℚ) := gainSize 0 (releaseBlocks A D (maxShear D c))
def highCap (A : Table m 2) (D c : ℚ) :=
  scaleCap (highGain A D c) (total (releaseBlocks A D (maxShear D c)))
def smallStep (A : Table m 2) (D c : ℚ) := spacing (highCap A D c) (vertexBound (m+1)) c
def actualBlocks (A : Table m 2) (D c : ℚ) :=
  releaseBlocks A D (actualShear D c (smallStep A D c))

theorem worst_gain (A : Table m 2) (D c : ℚ) : 1 < highGain A D c := by
  unfold highGain gainSize; omega

theorem high_one (A : Table m 2) (D c : ℚ) : 1 ≤ highCap A D c :=
  scale_one (worst_gain _ _ _) (total_nn _)

theorem available {R : ℚ} (hl : LetterList D R (release D c δ A)) (i : Fin m) :
    PlanarSpectrum (A i) D := by simpa [release] using (hl.2.2.2.2.2 i.castSucc).1

theorem blocks_ok (hd : 0 < D) (he : D < 1) (hs : ∀ i, PlanarSpectrum (A i) D)
    (hc : c ≠ 0) (i : Fin (m+1)) :
    BlockFor (release D c (smallStep A D c) A i) (actualBlocks A D c i) ∧
      blockSize (actualBlocks A D c i) ≤ 22 := by
  cases i using Fin.lastCases with
  | cast i => simpa [actualBlocks,releaseBlocks,release,selectedBlocks] using find_ok hd he (hs i)
  | last =>
    obtain ⟨hp,hu,ht,_⟩ := spacing_spec (N := vertexBound (m+1)) (high_one A D c) hc
    obtain ⟨h₁,h₂,_⟩ := shear_spec hd he hp hu ht
    simp only [release,actualBlocks,releaseBlocks,append_last]
    exact ⟨moving_ok hd he h₁ h₂,moving_size _ _⟩

end PolyCircuit
end OpenLoop
end
