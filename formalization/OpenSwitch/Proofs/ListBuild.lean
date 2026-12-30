module

public import OpenSwitch.Proofs.ListAccess

/-!
Build lists by bounded iteration, including tables of varying size and pointwise maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

def stageCode (c : ι → Bits) {n : ι → ℕ} (z : Stage n) :=
  join (c z.1) (unary z.2.val)

theorem stageBase (c : ι → Bits) (n : ι → ℕ) :
    Fast (stageCode c (n := n)) (fun z => c z.1) ∧
      Works (stageCode c (n := n)) (fun z => z.2.val) :=
  ⟨(Fast.projections (fun z : Stage n => c z.1) (fun z => unary z.2.val)).1,
    (Fast.projections (fun z : Stage n => c z.1) (fun z => unary z.2.val)).2.1⟩

theorem stageBound (h : Works c u) {t : Stage u → ℕ}
    (ht : Small (fun z => (stageCode c z).length) t) :
    ∃ q : ι → ℕ, Small (fun i => (c i).length) q ∧ ∀ z : Stage u, t z ≤ q z.1 := by
  obtain ⟨p,hp⟩ := ht
  have hl := (((Small.const 2).mul (Small.refl (fun i => (c i).length))).add
    (Small.const 1)).add h.bound
  refine ⟨_,hl.eval p,fun z => (hp z).trans (eval_le p ?_)⟩
  simp [stageCode]

namespace Works

theorem ofFn {n : ι → ℕ} {w : ∀ i, Fin (n i) → α} (h : Works c n)
    (hk : ∀ (d : Stage n → Bits), Fast d (fun z => c z.1) → Works d (fun z => z.2.val) →
      Works d (fun z => w z.1 z.2)) : Works c fun i => List.ofFn (w i) := by
  let l (i : ι) := List.ofFn (w i)
  have hw := hk _ (stageBase c n).1 (stageBase c n).2
  obtain ⟨q,hq,ht⟩ := stageBound h hw.size
  have hlen : Small (fun i => (c i).length) (fun i => weight (l i)) := by
    refine (h.bound.mul (((Small.const 2).mul hq).add (Small.const 1))).mono fun i => ?_
    change weight (List.ofFn (w i)) ≤ _
    refine (wt_bound (l := List.ofFn (w i)) (m := q i) ?_).trans (by simp)
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact ht ⟨i,j⟩
  have hh : Works c (fun i => (l i).take (n i)) := by
    refine iterate (fun i j => (l i).take j) h (by simp only [List.take_zero]; exact const [])
      hlen (fun _ _ _ => wt_take ..) ?_
    intro d hd hj ha
    refine (ha.append (hk d hd hj).singleton).eq fun z => ?_
    have hz : z.2.val < (l z.1).length := by simp [l]
    rw [List.take_succ_eq_append_getElem hz]
    simp [l]
  exact hh.eq fun i => List.take_of_length_le (by simp [l])

theorem build {l : ι → List α} (h : Works c fun i => (l i).length)
    (hk : ∀ (d : Stage (fun i => (l i).length) → Bits), Fast d (fun z => c z.1) →
      Works d (fun z => z.2.val) → Works d (fun z => (l z.1).get z.2)) :
    Works c l := by
  simpa using h.ofFn (w := fun i j => (l i).get j) hk

theorem map {l : ι → List α} (h : Works c l) (F : ι → α → β)
    (hk : ∀ (d : Stage (fun i => (l i).length) → Bits), Fast d (fun z => c z.1) →
      Works d (fun z => (l z.1).get z.2) →
      Works d (fun z => F z.1 ((l z.1).get z.2))) :
    Works c fun i => (l i).map (F i) := by
  have hu := h.length.ofFn (w := fun i j => F i ((l i).get j))
    (fun d hd hj => hk d hd ((h.along Sigma.fst hd).get hj fun z => z.2.isLt))
  exact hu.eq fun i => by rw [← Function.comp_def (f := F i), ← List.map_ofFn]; simp

theorem range (h : Works c u) : Works c fun i => List.range (u i) := by
  refine ((h.ofFn (w := fun _ j => j.val)) (fun _ _ hj => hj)).eq fun i => ?_
  apply List.ext_getElem <;> simp

theorem reverse {l : ι → List α} (h : Works c l) : Works c fun i => (l i).reverse := by
  refine build (by simpa only [List.length_reverse] using h.length) ?_
  intro d hd hj
  have hw := h.along Sigma.fst hd
  refine (hw.get ((hw.length.minus (const 1)).minus hj) ?_).eq ?_
  · intro z
    have hz := z.2.isLt
    simp only [List.length_reverse] at hz
    omega
  · intro z
    simp [List.getElem_reverse,Nat.sub_sub,add_comm]

theorem replicate (h : Works c u) (l : Works c f) :
    Works c fun i => List.replicate (u i) (f i) := by
  refine (h.ofFn (w := fun i _ => f i) (fun _ hd _ => l.along Sigma.fst hd)).eq fun i => ?_
  apply List.ext_getElem <;> simp

end Works

end OpenLoop.Timed
end
