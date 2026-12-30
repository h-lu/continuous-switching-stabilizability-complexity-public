module

public import OpenSwitch.Proofs.ListBuild

/-!
Bounded quantifiers, folds and scans with polynomially many stages.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

theorem Tests.allFin {P : ∀ i, Fin (u i) → Prop} (h : Works c u)
    (hk : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Tests d (fun z => P z.1 z.2)) : Tests c fun i => ∀ j, P i j := by
  let p (i : ι) (n : ℕ) := ∀ j : Fin (u i), j.val < n → P i j
  suffices hp : Tests c fun i => p i (u i) from
    hp.iff fun i => ⟨fun h j => h j j.2,fun h j _ => h j⟩
  refine Works.iterate (fun i n => @decide (p i n) (Classical.propDecidable _)) h
    (by simp [p]; exact Works.const _) (Small.const 1) (by simp) ?_
  intro d hd hj ha
  change Tests d (fun z => p z.1 (z.2.val+1))
  have hh : Tests d (fun z => p z.1 z.2.val) := ha
  refine (hh.and (hk d hd hj)).iff fun z => ?_
  constructor
  · rintro ⟨hl,hr⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · exact hl j h
    · rw [Fin.ext h]; exact hr
  · intro hh
    exact ⟨fun j h => hh j (Nat.lt_succ_of_lt h),hh _ (Nat.lt_succ_self _)⟩

theorem Tests.anyFin {P : ∀ i, Fin (u i) → Prop} (h : Works c u)
    (hk : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Tests d (fun z => P z.1 z.2)) : Tests c fun i => ∃ j, P i j :=
  (Tests.allFin (P := fun i j => ¬P i j) h (fun d hd hj => (hk d hd hj).not)).not.iff fun _ =>
    by simp

theorem Tests.forallLt {P : ι → ℕ → Prop} (h : Works c u)
    (hk : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Tests d (fun z => P z.1 z.2.val)) : Tests c fun i => ∀ j < u i, P i j :=
  (Tests.allFin (P := fun i j => P i j.val) h hk).iff fun _ => Fin.forall_iff

theorem Tests.existsLt {P : ι → ℕ → Prop} (h : Works c u)
    (hk : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Tests d (fun z => P z.1 z.2.val)) : Tests c fun i => ∃ j < u i, P i j :=
  (Tests.anyFin (P := fun i j => P i j.val) h hk).iff fun _ => ⟨fun ⟨j,h⟩ => ⟨j.val,j.2,h⟩,fun ⟨j,h,p⟩ => ⟨⟨j,h⟩,p⟩⟩

namespace Works

theorem fold {l : ι → List α} (h : Works c l) (F : ι → β → α → β)
    {a : ι → β} (ha : Works c a)
    {t : ι → ℕ} (hsize : Small (fun i => (c i).length) t)
    (hs : ∀ i j, j ≤ (l i).length → weight (((l i).take j).foldl (F i) (a i)) ≤ t i)
    (ht : ∀ (d : Stage (fun i => (l i).length) → Bits), Fast d (fun z => c z.1) →
      Works d (fun z => ((l z.1).take z.2.val).foldl (F z.1) (a z.1)) →
      Works d (fun z => (l z.1).get z.2) →
      Works d (fun z => F z.1 (((l z.1).take z.2.val).foldl (F z.1) (a z.1))
        ((l z.1).get z.2))) :
    Works c fun i => (l i).foldl (F i) (a i) := by
  suffices hw : Works c fun i => ((l i).take (l i).length).foldl (F i) (a i) by simpa using hw
  refine iterate (fun i j => ((l i).take j).foldl (F i) (a i)) h.length ha hsize hs ?_
  intro d hd hj hx
  refine (ht d hd hx ((h.along Sigma.fst hd).get hj fun z => z.2.isLt)).eq fun z => ?_
  rw [List.take_succ_eq_append_getElem z.2.isLt,List.foldl_append]
  rfl

theorem scan {l : ι → List α} (h : Works c l) (F : ι → α → ℕ)
    (hk : ∀ (d : Stage (fun i => (l i).length) → Bits), Fast d (fun z => c z.1) →
      Works d (fun z => (l z.1).get z.2) →
      Works d (fun z => F z.1 ((l z.1).get z.2))) :
    Works c fun i => ((l i).map (F i)).sum := by
  have hw := h.map F hk
  have hs (l : List ℕ) : l.sum ≤ weight l := by
    induction l <;> simp; omega
  let v (i : ι) := (l i).map (F i)
  suffices hu : Works c fun i => ((v i).take (v i).length).sum by simpa only [List.take_length] using hu
  refine iterate (fun i j => ((v i).take j).sum) hw.length
    (by simp; exact const _) hw.size (fun _ _ _ => ?_) ?_
  · rw [wt_nat]; exact (hs _).trans (wt_take ..)
  · intro d hd hj hx
    refine (hx.add ((hw.along Sigma.fst hd).get hj fun z => z.2.isLt)).eq ?_
    intro z
    rw [List.take_succ_eq_append_getElem z.2.isLt,List.sum_append,List.sum_singleton]

theorem sumFin {F : ∀ i, Fin (u i) → ℕ} (h : Works c u)
    (hk : ∀ (d : Stage u → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Works d (fun z => F z.1 z.2)) : Works c fun i => ∑ j, F i j := by
  have hh := (h.ofFn hk).scan (fun _ => id) fun _ _ hw => hw
  simpa [List.sum_ofFn] using hh

theorem flatten {l : ι → List (List α)} (h : Works c l) :
    Works c (fun i => (l i).flatten) := by
  have hs (l : List (List α)) : weight l.flatten ≤ weight l := by
    induction l <;> simp; omega
  suffices hw : Works c fun i => ((l i).take (l i).length).flatten by simpa using hw
  refine iterate (fun i j => ((l i).take j).flatten) h.length
    (by simp; exact const []) h.size (fun _ _ _ => (hs _).trans (wt_take ..)) ?_
  intro d hd hj ha
  refine (ha.append ((h.along Sigma.fst hd).get hj fun z => z.2.isLt)).eq fun z => ?_
  rw [List.take_succ_eq_append_getElem z.2.isLt,List.flatten_append]
  simp
end Works

end OpenLoop.Timed
end
