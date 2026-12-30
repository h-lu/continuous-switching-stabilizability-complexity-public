module

public import OpenSwitch.Proofs.TableTime

/-!
Check the canonical input format before applying a table algorithm to the ordinary or
fixed-order language.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

variable {m d : ι → ℕ} {L : ∀ i, Table (m i) (d i)}

theorem Tests.guard {P Q : ι → Prop} (hp : Tests c P)
    (hq : Tests (fun k : {i // P i} => c k) (fun k => Q k)) :
    Tests c (fun i => P i ∧ Q i) :=
  hp.split (hq.iff fun k => (and_iff_right k.2).symm)
    ((Tests.const False).iff fun k => by simp [k.2])

def validInput (w : Bits) := 0 < (capped w).1 ∧ 0 < (capped w).2.1 ∧
  w = encode (asTable (capped w))

theorem valid_iff (w : Bits) (P : Problem) :
    language P w ↔ validInput w ∧
      P (capped w).1 (capped w).2.1 (asTable (capped w)) := by
  constructor
  · rintro ⟨m,d,L,hm,hd,rfl,h⟩
    unfold validInput
    rw [capped_encode L hm hd,asTable_raw]
    exact ⟨⟨hm,hd,rfl⟩,h⟩
  · exact fun ⟨⟨hm,hd,he⟩,hp⟩ => ⟨_,_,_,hm,hd,he,hp⟩

theorem Works.valid {w : ι → Bits} (h : Works c w) : Tests c (fun i => validInput (w i)) :=
  ((const 0).lt h.capped.fst).and (((const 0).lt h.capped.snd.fst).and
    (h.sameBits h.capped.asTable.encode))

theorem Tests.language (P : Problem) (h : ∀ {ι : Type} {c : ι → Bits}
    {m d : ι → ℕ} {L : ∀ i, Table (m i) (d i)}, TableTime c L →
    (∀ i, 0 < m i) → (∀ i, 0 < d i) → Tests c (fun i => P (m i) (d i) (L i))) :
    Tests write (OpenLoop.language P) := by
  have hw : Works (write : Bits → Bits) (fun i => i) := Works.self _
  simp_rw [funext (fun w => propext (valid_iff w P))]
  refine hw.valid.guard ?_
  exact h (hw.capped.asTable.sub Subtype.val) (fun i => i.2.1) (fun i => i.2.2.1)

theorem Tests.fixedDim (P : Problem) (D : ℕ)
    (h : ∀ {ι : Type} {c : ι → Bits} {m : ι → ℕ} {L : ∀ i, Table (m i) D},
      TableTime c (d := fun _ => D) L → (∀ i, 0 < m i) → (0 < D) →
      Tests c (fun i => P (m i) D (L i))) :
    Tests write (restricted (fun _ d _ => d = D) P) := by
  have ht {ι : Type} {c : ι → Bits} {m d : ι → ℕ} {L : ∀ i, Table (m i) (d i)}
      (hl : TableTime c L) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) (he : ∀ i, d i = D) :
      Tests c (fun i => P (m i) (d i) (L i)) := by
    have hh : d = fun _ => D := funext he
    subst d
    by_cases hp : 0 < D
    · exact h hl hm hp
    · exact (Tests.const False).iff fun i => (hp (hd i)).elim
  refine Tests.language _ ?_
  intro ι c m d L hl hm hd
  exact (hl.dim.same (Works.const D)).guard (ht (hl.sub Subtype.val)
    (fun i => hm _) (fun i => hd _) fun i => i.2)

end OpenLoop.Timed
end
