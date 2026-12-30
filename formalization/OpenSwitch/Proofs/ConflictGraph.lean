module

public import OpenSwitch.Proofs.TilesSound
public import OpenSwitch.Proofs.GraphMin

/-!
Encode compatible finite choices by an independent set with one vertex at each position.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


namespace Conflict

variable {I A : Type} {n : ℕ} (e : Fin n ≃ I × A) (C : I → A → I → A → Prop)

def allowed (i j : Fin n) :=
  i = j ∨ ((e i).1 ≠ (e j).1 ∧ C (e i).1 (e i).2 (e j).1 (e j).2 ∧
    C (e j).1 (e j).2 (e i).1 (e i).2 ∧
    C (e i).1 (e i).2 (e i).1 (e i).2 ∧ C (e j).1 (e j).2 (e j).1 (e j).2)

def graph : Graph n := fun i j => decide (¬ allowed e C i j)

theorem simple : Simple (graph e C) := by
  constructor
  · intro i; simp [graph,allowed]
  · intro i j
    simp only [graph,decide_eq_decide,not_iff_not]
    simp only [allowed,ne_eq,eq_comm (a := j),eq_comm (a := (e j).1)]
    tauto

theorem correct [Fintype I] (hI : 2 ≤ Fintype.card I) :
    Fintype.card I ≤ alpha (graph e C) ↔ ∃ f : I → A, ∀ i j, C i (f i) j (f j) := by
  constructor
  · intro h
    obtain ⟨s,hs,hc⟩ := maximum_set (graph e C)
    let g : s → I := fun a => (e a.val).1
    have ha (a b : s) (hne : a ≠ b) :
        g a ≠ g b ∧ C (g a) (e a.val).2 (g b) (e b.val).2 ∧
          C (g a) (e a.val).2 (g a) (e a.val).2 := by
      have hd : a.val ≠ b.val := fun he => hne (Subtype.ext he)
      have hl : allowed e C a.val b.val := by
        simpa [graph] using hs _ a.2 _ b.2 hd
      exact ⟨(hl.resolve_left hd).1,(hl.resolve_left hd).2.1,(hl.resolve_left hd).2.2.2.1⟩
    have hi : Function.Injective g :=
      fun a b he => by_contra fun hne => (ha a b hne).1 he
    have hb : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,le_antisymm
        (Fintype.card_le_of_injective g hi) (by simpa [hc] using h)⟩
    choose f hf using hb.2
    have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hI
    let a (i : I) := (e (f i).val).2
    have hne (i j : I) (hne : i ≠ j) : C i (a i) j (a j) := by
      have hh : f i ≠ f j := fun e => hne (by rw [← hf i,e,hf])
      simpa only [hf,a] using (ha _ _ hh).2.1
    refine ⟨a,fun i j => ?_⟩
    by_cases he : i = j
    · subst j
      obtain ⟨k,hk⟩ := exists_ne i
      have hh : f i ≠ f k := fun e => hk (by rw [← hf k,← e,hf])
      simpa only [hf,a] using (ha _ _ hh).2.2
    exact hne i j he
  · rintro ⟨f,hf⟩
    let g (i : I) := e.symm (i,f i)
    have hi : Function.Injective g :=
      fun i j h => congrArg Prod.fst (e.symm.injective h : (i,f i) = (j,f j))
    have hs : Independent (graph e C) (Finset.univ.image g) := by
      intro a ha b hb hne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      have hij : i ≠ j := fun he => hne (congrArg _ he)
      simp [graph,allowed,g,hij,hf]
    simpa [Finset.card_image_of_injective _ hi] using hs.le_alpha
end Conflict

end OpenLoop.Timed
end
