module

public import OpenSwitch.Proofs.Addresses

/-!
Track complete transitions, partial packets and invalid moves through arbitrary planar words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Letters
variable {D R s x y ξ q : ℚ} {u v : QVec 2} {M : RatMat 2}

variable {C k : ℚ} {E : Type} {f g : E → ℚ} {L : E → Packet}
    {ok : E → Prop} {T : ℚ → ℚ → Prop} {A : Table m 2}

def Available (A : Table m 2) (M : RatMat 2) := ∃ i, A i = M
def Reach (A : Table m 2) (x : ℚ) : Prop :=
  ∃ w, Line x ((discrete A w).mulVec startLine)

theorem Reach.zero (A : Table m 2) : Reach A 0 :=
  ⟨[],by simp [Line,startLine,discrete]⟩

theorem Reach.next (h : Reach A x) (hv : Available A M) (ha : Moves M x y) :
    Reach A y := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨i,rfl⟩ := hv
  refine ⟨w++[i],?_⟩
  simpa [discrete,Matrix.mulVec_mulVec] using ha _ hw

theorem Reach.packet {F : Packet} (h : Reach A x)
    (hv : ∀ i, Available A (F i)) (ha : Crossing F ξ k x y) : Reach A y := by
  obtain ⟨a,b,c,_,_,_,h₀,h₁,h₂,h₃⟩ := ha.run
  exact (((h.next (hv 0) h₀).next (hv 1) h₁).next (hv 2) h₂).next (hv 3) h₃

abbrev Base (T : ℚ → ℚ → Prop) (x : ℚ) := ∃ s, T s x

inductive Pending (T : ℚ → ℚ → Prop) (F : Packet) (ξ k : ℚ) : Fin 4 → ℚ → Prop
  | third {x y : ℚ} : Near (ξ+2*k) x → Moves (F 3) x y → Base T y → Pending T F ξ k 3 x
  | second {x y : ℚ} : Near (ξ-k) x → Moves (F 2) x y → Pending T F ξ k 3 y → Pending T F ξ k 2 x
  | first {x y : ℚ} : Near (ξ-2*k) x → Moves (F 1) x y → Pending T F ξ k 2 y → Pending T F ξ k 1 x

theorem Pending.origin {F : Packet} {i : Fin 4} (h : Pending T F ξ k i x) :
    i ≠ 0 ∧ Near (place ξ k i) x := by
  cases h with
  | first hn _ _ | second hn _ _ | third hn _ _ => exact ⟨by decide,hn⟩

def Valid (R : ℚ) (f g : E → ℚ) (ok : E → Prop) (L : E → Packet) (T : ℚ → ℚ → Prop)
    (u : QVec 2) := Far R u ∨ ∃ x, Line x u ∧
      (Base T x ∨ ∃ e i, ok e ∧ Pending T (L e) (f e) (g e) i x)

theorem Valid.base (h : Line x u) (ht : Base T x) : Valid R f g ok L T u :=
  Or.inr ⟨x,h,Or.inl ht⟩

theorem Valid.mid {e : E} {i : Fin 4} (h : Line x u) (he : ok e)
    (ht : Pending T (L e) (f e) (g e) i x) : Valid R f g ok L T u :=
  Or.inr ⟨x,h,Or.inr ⟨_,_,he,ht⟩⟩

def Alone (T : ℚ → ℚ → Prop) (C D R : ℚ) (M : RatMat 2) : Prop :=
  ∃ s, Site C s ∧ Guards D R s M ∧ ∀ x, T s x → ∃ y, Moves M x y ∧ Base T y

structure Protocol (C D R : ℚ) (f g : E → ℚ) (ok : E → Prop) (L : E → Packet)
    (T : ℚ → ℚ → Prop) : Prop where
  addr : Addresses C R f g
  start : T 0 0
  localize : ∀ s x, T s x → Site C s ∧ Near s x
  posted : ∀ e, ok e → Posted D R (f e) (g e) (L e)
  advance : ∀ e, ok e → ∀ x, T (f e) x → ∃ y, Crossing (L e) (f e) (g e) x y ∧ Base T y

variable (h : Protocol C D R f g ok L T)
include h

theorem Protocol.single (ht : Valid R f g ok L T u) (ha : Alone T C D R M) :
    Valid R f g ok L T (M.mulVec u) := by
  obtain ⟨s,hs,hg,hm⟩ := ha
  rcases ht with ht|⟨x,hx,⟨r,hr⟩|⟨e,i,_,hp⟩⟩
  · exact Or.inl (hg.far _ ht)
  · obtain ⟨hu,hn⟩ := h.localize _ _ hr
    by_cases he : r=s
    · subst r
      obtain ⟨y,hy,hb⟩ := hm _ hr
      exact .base (hy _ hx) hb
    exact Or.inl (hg.wrong _ _ hx (hn.wrong (hu.sep hs he)))
  · exact Or.inl (hg.wrong _ _ hx (hp.origin.2.wrong (h.addr.far_mid hs e hp.origin.1)))

theorem Protocol.series (ht : Valid R f g ok L T u) {e : E} (he : ok e) (i : Fin 4) :
    Valid R f g ok L T ((L e i).mulVec u) := by
  have hg := h.posted e he i
  rcases ht with ht|⟨x,hx,⟨r,hr⟩|⟨j,l,hj,hp⟩⟩
  · exact Or.inl (hg.far _ ht)
  · obtain ⟨hu,hn⟩ := h.localize _ _ hr
    by_cases hi : i = 0
    · subst i
      by_cases hs : r=f e
      · subst r
        obtain ⟨y,hy,hb⟩ := h.advance e he _ hr
        obtain ⟨a,b,c,h₁,h₂,h₃,m₀,m₁,m₂,m₃⟩ := hy.run
        exact .mid (m₀ _ hx) he (.first h₁ m₁ (.second h₂ m₂ (.third h₃ m₃ hb)))
      exact Or.inl (hg.wrong _ _ hx (hn.wrong (hu.sep (h.addr.site e) hs)))
    exact Or.inl (hg.wrong _ _ hx (hn.wrong (by rw [abs_sub_comm]; exact h.addr.far_mid hu e hi)))
  · obtain ⟨hl,hn⟩ := hp.origin
    by_cases hi : i = 0
    · subst i
      exact Or.inl (hg.wrong _ _ hx (hn.wrong (h.addr.far_mid (h.addr.site e) j hl)))
    by_cases hs : j = e ∧ l = i
    · obtain ⟨rfl,rfl⟩ := hs
      cases hp with
      | third _ hm hb => exact .base (hm _ hx) hb
      | first _ hm hb | second _ hm hb => exact .mid (hm _ hx) hj hb
    exact Or.inl (hg.wrong _ _ hx (hn.wrong (h.addr.unique _ _ _ _ hl hi (not_and_or.mp hs))))

theorem Protocol.products (ha : ∀ i, Alone T C D R (A i) ∨
    ∃ e j, ok e ∧ A i = L e j) (w : List (Fin m)) :
    Valid R f g ok L T ((discrete A w).mulVec startLine) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [discrete,List.reverse_nil,List.map_nil,List.prod_nil,Matrix.one_mulVec]
    exact .base (by simp [Line,startLine] : Line 0 _) ⟨0,h.start⟩
  | append_singleton w i ih =>
    rw [show discrete A (w++[i]) = A i * discrete A w by simp [discrete],
      ← Matrix.mulVec_mulVec]
    rcases ha i with hh|⟨e,j,he,hj⟩
    · exact h.single ih hh
    · rw [hj]; exact h.series ih he _

theorem Protocol.outcome (ht : Valid R f g ok L T u) :
    Far R u ∨ ∃ x, Line x u ∧ (Base T x ∨ C+1/2 ≤ |x|) := by
  rcases ht with hh|⟨x,hx,hb|⟨e,i,_,hp⟩⟩
  · exact Or.inl hh
  · exact Or.inr ⟨x,hx,Or.inl hb⟩
  · refine Or.inr ⟨x,hx,Or.inr ?_⟩
    obtain ⟨hi,hn⟩ := hp.origin
    change |x-post f g e i| < 1/4 at hn
    rw [abs_sub_comm] at hn
    linarith [h.addr.distant e i hi,abs_sub_abs_le_abs_sub (post f g e i) x]

end Letters
end OpenLoop
end
