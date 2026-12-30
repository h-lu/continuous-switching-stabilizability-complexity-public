module

public import OpenSwitch.Proofs.CheckStates

/-!
Assemble the planar alphabet and check its catalogue before and after adding the release
letter.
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

variable {h B j : ℕ} {G : Program h DigitOp}

namespace Equipment
variable (S : Equipment G B) {z t : FractionZ} {p : Fin h}

abbrev Init := affineLetter S.D (S.D*(shift G.initial+code S.P 1))
abbrev Diag := affineLetter S.D 0
abbrev Special := affineLetter S.D (2*(1-S.D))
def c (j : ℕ) := -finishAt-2*code S.P j
abbrev Out (j : ℕ) (δ : ℚ) := affineLetter S.D (S.c j+S.D*δ)

theorem site_const (k : ℤ) (hk : |k| ≤ 20) : Site (region h) (k:ℚ) :=
  ⟨le_trans (by exact_mod_cast hk : |(k:ℚ)| ≤ 20) (region_ge _),k,rfl⟩

theorem at_zero (hs : S.State j 0 x) : x = 0 := by
  rcases S.state_cases hs with ⟨_,hx⟩|⟨h,_⟩|⟨h,_⟩
  · exact hx
  · norm_num at h
  · norm_num [compareAt] at h

theorem invalid (hs : S.State j s x) (he : s = -2 ∨ s = finishAt) : False := by
  rcases S.state_cases hs with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;>
    rcases he with rfl|rfl <;> norm_num [compareAt,finishAt] at h

theorem diag_alone (j : ℕ) : Alone (S.State j) (region h) S.D S.R S.Diag := by
  have hs : Site (region h) 0 := by simpa using site_const (h := h) 0 (by decide)
  refine ⟨0,hs,affine_guard S.positive S.rd (S.addr.inside hs) (by norm_num)
    (by linarith [S.scale]),fun x hx => ⟨0,?_,0,Or.inl ⟨rfl,rfl⟩⟩⟩
  exact fun _ hu => hu.affine S.positive.ne' (by rw [S.at_zero hx]; ring)

theorem start_move : Moves S.Init 0 (shift G.initial+code S.P 1) :=
  fun _ hu => hu.affine S.positive.ne' (by ring)

theorem init_alone (j : ℕ) : Alone (S.State j) (region h) S.D S.R S.Init := by
  have hs : Site (region h) 0 := by simpa using site_const (h := h) 0 (by decide)
  refine ⟨0,hs,affine_guard S.positive S.rd (S.addr.inside hs) ?_
    (by linarith [S.scale]),fun x hx => ⟨_,?_,_,Or.inr (Or.inl ⟨_,_,_,S.initial,rfl,rfl⟩)⟩⟩
  · have hh : |shift G.initial+code S.P 1| ≤ S.R := by
      rw [abs_le]; constructor <;> linarith [shift_bound G.initial,
        abs_le.mp (S.local_here S.initial).2,S.addr.outside,S.rd]
    rw [add_zero,abs_mul,abs_of_pos S.positive]
    linarith [mul_le_mul_of_nonneg_left hh S.positive.le,S.scale]
  · rw [S.at_zero hx]; exact S.start_move

theorem special_alone (j : ℕ) : Alone (S.State j) (region h) S.D S.R S.Special := by
  have hs : Site (region h) (-2) := by simpa using site_const (h := h) (-2) (by decide)
  refine ⟨-2,hs,affine_guard S.positive S.rd (S.addr.inside hs) ?_
    (by linarith [S.scale]),fun _ hx => (S.invalid hx (.inl rfl)).elim⟩
  rw [abs_le]; constructor <;> linarith [S.positive,S.small]

theorem c_ne (hj : 2 ≤ j) : S.c j ≠ 0 := by
  unfold c finishAt; linarith [abs_le.mp (S.code_tiny hj)]

theorem out_alone (hj : 2 ≤ j) {δ : ℚ} (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    Alone (S.State j) (region h) S.D S.R (S.Out j δ) := by
  have hs : Site (region h) finishAt := by
    simpa [finishAt] using site_const (h := h) (-20) (by decide)
  refine ⟨_,hs,affine_guard S.positive S.rd (S.addr.inside hs) ?_
    (by linarith [S.scale]),fun _ hx => (S.invalid hx (.inr rfl)).elim⟩
  unfold c
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (S.code_tiny hj),mul_pos S.positive hd,
    mul_le_mul_of_nonneg_left hd' S.positive.le,S.small,code_pos S.pp S.plt (by omega : 0 < j)]

abbrev Index (G : Program h DigitOp) := Fin 3 ⊕ (Edge G × Fin 4)
abbrev size (G : Program h DigitOp) := Nat.card (Index G)
def index (G : Program h DigitOp) := Finite.equivFin (Index G)
theorem size_pos (G : Program h DigitOp) : 0 < size G :=
  Nat.card_pos

def alphabet (j : ℕ) : Index G → RatMat 2
  | .inl i => ![S.Diag,S.Special,S.Init] i
  | .inr (e,i) => if enabled j e then S.packets j e i else S.Diag

def table (j : ℕ) : Table (size G) 2 := fun i => S.alphabet j ((index G).symm i)

theorem tab_mem (j : ℕ) (i : Index G) : Available (S.table j) (S.alphabet j i) :=
  ⟨index G i,by simp [table]⟩

theorem get (j : ℕ) (e : Edge G) (he : enabled j e) (i : Fin 4) :
    Available (S.table j) (S.packets j e i) := by
  simpa [alphabet,he] using S.tab_mem j (.inr (e,i))

def Catalog (A : Table m 2) (j : ℕ) := ∀ i, Alone (S.State j) (region h) S.D S.R (A i) ∨
    ∃ e k, enabled j e ∧ A i = S.packets j e k

theorem catalog (j : ℕ) : S.Catalog (S.table j) j := by
  intro i
  unfold table
  rcases (index G).symm i with i|⟨e,k⟩
  · fin_cases i
    · exact Or.inl (S.diag_alone j)
    · exact Or.inl (S.special_alone j)
    · exact Or.inl (S.init_alone j)
  · by_cases he : enabled j e
    · exact Or.inr ⟨e,k,he,by simp [alphabet,he]⟩
    · simp only [alphabet,ite_eq_right he]
      exact Or.inl (S.diag_alone j)

theorem catalog_release (hj : 2 ≤ j) {δ : ℚ} (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    S.Catalog (release S.D (S.c j) δ (S.table j)) j := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa [release,appendMode] using Or.inl (b := ∃ e k, enabled j e ∧
      S.Out j δ = S.packets j e k) (S.out_alone hj hd hd')
  | cast i => simpa [release,appendMode] using S.catalog j i

theorem list {A : Table m 2} (ha : S.Catalog A j)
    (hd : Available A S.Diag) (hs : Available A S.Special) : LetterList S.D S.R A := by
  refine ⟨S.positive,by linarith [S.small],by linarith [S.rd],hd,hs,?_⟩
  intro i
  have ht : ∃ ξ, Guards S.D S.R ξ (A i) := by
    rcases ha i with ⟨s,_,hh,_⟩|⟨e,k,he,hk⟩
    · exact ⟨_,hh⟩
    · rw [hk]; exact ⟨_,S.guards e he k⟩
  obtain ⟨_,hh⟩ := ht
  exact ⟨hh.spec,hh.preserve⟩

theorem basic_list (j : ℕ) : LetterList S.D S.R (S.table j) :=
  S.list (S.catalog j) (S.tab_mem j (.inl 0)) (S.tab_mem j (.inl 1))

theorem release_list (hj : 2 ≤ j) {δ : ℚ} (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    LetterList S.D S.R (release S.D (S.c j) δ (S.table j)) := by
  apply S.list (S.catalog_release hj hd hd')
  · obtain ⟨i,hi⟩ := S.tab_mem j (.inl 0)
    exact ⟨i.castSucc,by simpa [release,appendMode] using! hi⟩
  · obtain ⟨i,hi⟩ := S.tab_mem j (.inl 1)
    exact ⟨i.castSucc,by simpa [release,appendMode] using! hi⟩

end Equipment

end Letters
end OpenLoop
end
