module

public import OpenSwitch.Proofs.Effective

/-!
Compose total computable functions on codes, even when validity of the specified inputs is
undecidable.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


/-- A single total algorithm on codes. The index type of the specified inputs
need not have any encoding or decidable validity predicate. -/
def Coded {ι α β : Type} [Primcodable α] [Primcodable β] (c : ι → α) (f : ι → β) : Prop :=
  ∃ g : α → β, Computable g ∧ ∀ i, g (c i) = f i

namespace Coded
variable {ι κ α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
variable {c : ι → α} {f : ι → β} {g : ι → γ}

theorem self (c : ι → α) : Coded c c := ⟨id,Computable.id,fun _ => rfl⟩
theorem const (b : β) : Coded c (fun _ => b) := ⟨_,Computable.const _,fun _ => rfl⟩

theorem eq (h : Coded c f) {g : ι → β} (he : ∀ i, f i = g i) : Coded c g :=
  funext he ▸ h

theorem along (h : Coded c f) (r : κ → ι) {d : κ → γ} (hc : Coded d (fun t => c (r t))) :
    Coded d (fun t => f (r t)) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,ht⟩ := hc
  exact ⟨_,hu.comp hv,fun t => by simp only [ht,he]⟩

theorem comp (h : Coded c f) {u : β → γ} (hu : Computable u) :
    Coded c (fun i => u (f i)) := by
  obtain ⟨v,hv,ht⟩ := h
  exact ⟨_,hu.comp hv,fun t => by simp only [ht]⟩

theorem pr (h : Coded c f) {u : β → γ} (hu : Primrec u) :
    Coded c (fun i => u (f i)) := h.comp hu.to_comp

theorem pair (h : Coded c f) (k : Coded c g) : Coded c (fun i => (f i,g i)) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,ht⟩ := k
  exact ⟨_,hu.pair hv,fun i => Prod.ext (he i) (ht i)⟩

theorem pr₂ (h : Coded c f) (k : Coded c g) {u : β → γ → δ} (hu : Primrec₂ u) :
    Coded c (fun i => u (f i) (g i)) := (h.pair k).pr hu

theorem fst {z : ι → β × γ} (h : Coded c z) : Coded c (fun i => (z i).1) := h.pr Primrec.fst
theorem snd {z : ι → β × γ} (h : Coded c z) : Coded c (fun i => (z i).2) := h.pr Primrec.snd
theorem append {l l' : ι → List β} (h : Coded c l) (k : Coded c l') :
    Coded c (fun i => l i ++ l' i) := h.pr₂ k Primrec.list_append
theorem single (h : Coded c f) : Coded c (fun i => [f i]) :=
  h.pr₂ (const []) Primrec.list_cons

theorem cond {z : ι → Bool} {g : ι → β} (hz : Coded c z) (hf : Coded c f) (hg : Coded c g) :
    Coded c (fun i => if z i then f i else g i) := by
  exact ((hz.pair (hf.pair hg)).pr (Primrec.cond Primrec.fst
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).eq fun i => by
      dsimp; cases z i <;> rfl

theorem index {l : ι → List β} {i : ι → ℕ} (h : Coded c l) (hi : Coded c i)
    [Inhabited β] (hb : ∀ t, i t < (l t).length) :
    Coded c (fun t => (l t)[i t]'(hb t)) :=
  (h.pr₂ hi (Primrec.list_getD default)).eq fun t => by simp [List.getD,hb]

theorem ofFn_at {n : ι → ℕ} {x : ∀ i, Fin (n i) → β}
    (h : Coded c (fun i => List.ofFn (x i))) (j : ∀ i, Fin (n i))
    (hj : Coded c (fun i => (j i).val)) [Inhabited β] :
    Coded c (fun i => x i (j i)) :=
  (h.pr₂ hj (Primrec.list_getD default)).eq fun _ => getD_ofFn _ _ _

theorem over_range {n : ι → ℕ} {x : ∀ i, Fin (n i) → β} (hn : Coded c n)
    (hx : Coded (fun z : Σ i, Fin (n i) => (c z.1,z.2.val)) (fun z => x z.1 z.2)) :
    Coded c (fun i => List.ofFn (x i)) := by
  obtain ⟨f,hf,he⟩ := hn
  obtain ⟨g,hg,ht⟩ := hx
  have h : Computable fun a => (List.range (f a)).map (fun j => g (a,j)) := by
    refine (Computable.nat_rec (h := fun a p => p.2 ++ [g (a,p.1)]) hf (Computable.const [])
      (Computable₂.mk (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (hg.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))))).of_eq ?_
    intro a; induction f a <;> simp_all [List.range_succ]
  refine ⟨_,h,fun i => ?_⟩
  rw [he]
  apply List.ext_getElem (by simp)
  intro j hj hk
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact ht ⟨i,j,by simpa using hk⟩

theorem finite_sum {n : ι → ℕ} {x : ∀ i, Fin (n i) → ℚ} (hn : Coded c n)
    (hx : Coded (fun z : Σ i, Fin (n i) => (c z.1,z.2.val)) (fun z => x z.1 z.2)) :
    Coded c (fun i => ∑ j, x i j) :=
  ((over_range (x := x) hn hx).pr Search.rat_sum_pr).eq fun i => by rw [List.sum_ofFn]

end Coded

end OpenLoop
end
