module

public import OpenSwitch.Proofs.OrbitRoot

/-!
Propagate generation from root coordinates to the ambient row and column spaces.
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

variable {R ε : ℚ} {l : QVec 3}

theorem represented (hs : FixedSlots P) (i : Fin n) : ∃ s, P.vertex s = i := by
  obtain ⟨s,hh,_⟩ := hs.2.2.2.2.2.2 i false (.inl rfl)
  exact ⟨s,hh.1⟩

theorem project_r (P : Preset m n h) (ε : ℚ) (s : Fin h) :
    realize (projections (circuit P ε)) s =
      rectReal ((circuit P ε).U (P.vertex s)) * rectReal ((circuit P ε).V s) :=
  rect_mult _ _

theorem ambient_col (ha : FixedData A P) (he : 0 < ε) (hl : LetterList D R A)
    (hc : Polygon A (circuit P ε) 1) :
    CyclicCol (realize (projections (circuit P ε))) (asReal (rootColumn (circuit P ε))) := by
  intro S hs hz
  have h₀ := ha.2.2.2.1
  have step (r : ℕ) (X : Vec 3) :
      (rectReal ((circuit P ε).U (go (base P) r))).mulVec X ∈ S := by
    induction r generalizing X with
    | zero => rw [go_zero]; exact root_col hl hc hs hz X
    | succ r ih =>
      obtain ⟨s,hv⟩ := represented h₀ (go (base P) (r+1))
      have hj : NextVertex (go (base P) r) (P.vertex s) := next_iff.mpr (by rw [go_add,hv])
      obtain ⟨Y,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (cross_unit ha he hj) X
      have hh := hs s _ (ih Y)
      rw [project_r,hv,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec (M := rectReal ((circuit P ε).V s))] at hh
      rw [← rect_mult] at hh
      exact hh
  apply Submodule.eq_top_of_nonempty_interior'
  apply (cone_full ha ε).mono
  apply interior_mono
  rintro _ ⟨X,_,rfl⟩
  apply S.sum_mem
  intro i _
  have hh : go (base P) i.val = i := Fin.ext (by simp [go,base,h₀.2.2.1,Nat.mod_eq_of_lt i.isLt])
  have ht := step i.val (X i)
  rw [hh] at ht
  exact ht

theorem ambient_row (ha : FixedData A P) (hr : Repeats P) (he : 0 < ε)
    (hl : LetterList D R A) (hc : Polygon A (circuit P ε) 1) (ht : Separates D l) :
    CyclicRow (realize (projections (circuit P ε))) (asReal (atRoot (circuit P ε) l)) := by
  intro S hs hf
  have h₀ := ha.2.2.2.1
  have step (r : ℕ) (s : Fin h) (hsr : remaining (P.vertex s) ≤ r) (X : Vec 3) :
      Matrix.vecMul X (rectReal ((circuit P ε).V s)) ∈ S := by
    induction r generalizing s X with
    | zero =>
      have heq : (P.vertex s).val = 0 := by unfold remaining at hsr; split at hsr <;> omega
      rw [root_unique h₀ heq]; exact root_row hl hc hs hf ht X
    | succ r ih =>
      by_cases heq : (P.vertex s).val=0
      · rw [root_unique h₀ heq]; exact root_row hl hc hs hf ht X
      obtain ⟨t,hv⟩ := represented h₀ (go (P.vertex s) 1)
      have hj : NextVertex (P.vertex s) (P.vertex t) := next_iff.mpr hv
      rw [remaining_next heq hj] at hsr
      obtain ⟨Y,rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr (cross_unit ha he hj) X
      have hh := hs s _ (ih t (by omega) Y)
      rw [project_r,← Matrix.vecMul_vecMul _ (rectReal ((circuit P ε).U (P.vertex s))),
        Matrix.vecMul_vecMul Y,← rect_mult] at hh
      exact hh
  apply full_of_dual
  intro z hz
  apply no_kernel ha hr he z
  intro s
  apply dot_null
  intro y
  rw [Matrix.dotProduct_mulVec]
  exact hz _ (step _ s le_rfl y)

theorem prior_cyclic (ha : FixedData A P) (he : 0 < ε) (hl : LetterList D R A)
    (hc : Polygon A (circuit P ε) 1) :
    CyclicCol (realize (projections (circuit P ε))) (asReal (priorColumn (circuit P ε))) := by
  intro S hs hz
  apply ambient_col ha he hl hc S hs
  have ht := hs (circuit P ε).root _ hz
  rw [realize,real_mulVec,(prior_cancel ha he).2] at ht
  exact ht

end PolyCircuit
end OpenLoop
end
