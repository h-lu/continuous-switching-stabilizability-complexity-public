module

public import OpenSwitch.Proofs.TraceInterval

/-!
Express the planar strict test by angular motion and trace and determinant inequalities on
segments.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Plane

def tr (A : RatMat 2) := A 0 0 + A 1 1
def curveDet (A B : RatMat 2) : Curve :=
  ((B 0 0-A 0 0)*(B 1 1-A 1 1)-(B 0 1-A 0 1)*(B 1 0-A 1 0),
   A 0 0*(B 1 1-A 1 1)+(B 0 0-A 0 0)*A 1 1-
     A 0 1*(B 1 0-A 1 0)-(B 0 1-A 0 1)*A 1 0,
   A 0 0*A 1 1-A 0 1*A 1 0)
def chord (A B : RatMat 2) (t : ℝ) : Mat 2 := (1-t) • realMat A + t • realMat B

theorem chord_trace (A B : RatMat 2) (t : ℝ) :
    (chord A B t).trace = traceAt (tr A) (tr B) t := by
  simp [chord,Matrix.trace_fin_two,realMat,tr,traceAt]

theorem chord_det (A B : RatMat 2) (t : ℝ) :
    (chord A B t).det = atX (curveDet A B) t := by
  simp [chord,Matrix.det_fin_two,realMat,curveDet,atX]
  ring

theorem negative_iff (A : Mat 2) : abscissa A < 0 ↔ A.trace < 0 ∧ 0 < A.det := by
  rw [abscissa_eq]
  constructor
  · intro h
    have hn : A.trace < 0 := by linarith [Real.sqrt_nonneg (disc A)]
    have hs := (Real.sqrt_lt' (neg_pos.mpr hn)).mp (show Real.sqrt (disc A) < -A.trace by linarith)
    unfold disc at hs
    exact ⟨hn,by linarith⟩
  · rintro ⟨hn,hp⟩
    have hs : Real.sqrt (disc A) < -A.trace :=
      (Real.sqrt_lt' (neg_pos.mpr hn)).mpr (by unfold disc; linarith)
    linarith

def witnessPair (A B : RatMat 2) :=
  tr A < 0 ∧ onSegment (curveDet A B) (traceEnd (tr A) (tr B))

theorem witness_iff (A B : RatMat 2) :
    witnessPair A B ↔ tr A < 0 ∧ ∃ t ∈ Icc (0:ℝ) 1, abscissa (chord A B t) < 0 := by
  unfold witnessPair
  refine and_congr_right fun ha => ?_
  rw [trace_segment ha]
  simp only [negative_iff,chord_trace,chord_det]

theorem pair_iff (L : Table m 2) :
    (∃ i j, witnessPair (L i) (L j)) ↔
      ∃ i j, ∃ t ∈ Icc (0:ℝ) 1, abscissa (chord (L i) (L j) t) < 0 := by
  simp only [witness_iff]
  constructor
  · exact fun ⟨i,j,_,h⟩ => ⟨i,j,h⟩
  rintro ⟨i,j,t,⟨ht,ht'⟩,h⟩
  by_cases hi : tr (L i) < 0
  · exact ⟨i,j,hi,t,⟨ht,ht'⟩,h⟩
  have hj : tr (L j) < 0 := by
    have hn := ((negative_iff _).mp h).1
    rw [chord_trace, traceAt] at hn
    by_contra! hh
    exact hn.not_ge (add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht') (by exact_mod_cast le_of_not_gt hi))
      (mul_nonneg ht (by exact_mod_cast hh)))
  exact ⟨j,i,hj,1-t,⟨by linarith,by linarith⟩,by simpa [chord,add_comm] using h⟩

theorem planar_test (hm : 0 < m) (L : Table m 2) (u : Control) :
    switching u .free m 2 L ↔
      (CanTurn (realize L) ∧ ∃ i, tr (L i) < 0) ∨
      (¬CanTurn (realize L) ∧ ∃ i j, witnessPair (L i) (L j)) := by
  change Stable (realize L) u .free ↔ _
  rw [stable_iff_optimal (c := .free) hm trivial]
  have hl := least hm (realize L) u
  rw [show optimal (realize L) u .free < 0 ↔
      ∃ r ∈ planarCandidates (realize L), r < 0 from
    ⟨fun h => ⟨_,hl.1,h⟩,fun ⟨_,hr,h⟩ => (hl.2 hr).trans_lt h⟩]
  by_cases hc : CanTurn (realize L)
  · simp only [planarCandidates,hc,ite_true,mem_ofPred_eq,true_and,not_true_eq_false,false_and,or_false]
    have he (i : Fin m) : (realize L i).trace / 2 < 0 ↔ tr (L i) < 0 := by
      rw [div_lt_iff₀ (by norm_num),zero_mul]
      simp [realize,realMat,Matrix.trace_fin_two,tr]
      norm_cast
    constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩; exact ⟨i,(he i).mp h⟩
    · exact fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,(he i).mpr h⟩
  · simp only [planarCandidates,hc,ite_false,mem_ofPred_eq,false_and,not_false_eq_true,true_and,
      false_or,pair_iff]
    constructor
    · rintro ⟨_,⟨i,j,t,ht,rfl⟩,h⟩; exact ⟨i,j,t,ht,h⟩
    · exact fun ⟨i,j,t,ht,h⟩ => ⟨_,⟨i,j,t,ht,rfl⟩,h⟩

end Plane

end OpenLoop
end
