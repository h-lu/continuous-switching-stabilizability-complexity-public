module

public import OpenSwitch.Proofs.RootWords

/-!
Bound square readouts on forward paths and paths containing jumps, and characterize zero by a
planar hit.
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

variable {C : Circuit n h} {w : List (Fin h)} {ε : ℚ} {p : List (Fin m)}
  {R : ℚ} {B : ℕ} {f : QVec 2}

def SquareData (A : Table m 2) (f : QVec 2) (B : ℕ) :=
  1 < B ∧ f 1 = 1 ∧ ∀ w : List (Fin m), 0 < w.length →
    let r := pairQ f ((discrete A w).mulVec startLine)
    r ≠ 0 → 1 / (B : ℚ)^w.length ≤ |r|

theorem SquareData.bound (h : SquareData A f B) (p : List (Fin m))
    (hn : pairQ f ((discrete A p).mulVec startLine) ≠ 0) :
    1 ≤ (B:ℚ)^(2*p.length)*pairQ f ((discrete A p).mulVec startLine)^2 := by
  have hb : (1:ℚ) < B := by exact_mod_cast h.1
  cases p with
  | nil => simp [startLine,pairQ,h.2.1]
  | cons i p =>
    have hl := h.2.2 (i::p) (by simp) hn
    have ht := (div_le_iff₀ (by positivity)).mp hl
    have hs := pow_le_pow_left₀ zero_le_one ht 2
    rw [one_pow,mul_pow,sq_abs,mul_comm,← pow_mul,Nat.mul_comm] at hs
    exact hs

theorem boosted_square (hl : LetterList D R A) (hf : SquareData A f B)
    (hg : 4*B^(2*(2*m)) ≤ C.G^4) {r : ℕ} (hp : p.length ≤ 2*m*r)
    (hn : pairQ f ((discrete A p).mulVec startLine) ≠ 0) :
    1 ≤ ((C.G:ℚ)^(4*r)*(discrete A p).det⁻¹)*pairQ f ((discrete A p).mulVec startLine)^2 := by
  have hb : (1:ℚ) < B := by exact_mod_cast hf.1
  have hd := hl.1
  have hh : (B:ℚ)^(2*(2*m)) ≤ (C.G:ℚ)^4 := by exact_mod_cast (show B^(2*(2*m)) ≤ C.G^4 by omega)
  refine (hf.bound p hn).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  calc
    (B:ℚ)^(2*p.length) ≤ (B:ℚ)^(2*(2*m*r)) := pow_le_pow_right₀ hb.le (Nat.mul_le_mul_left _ hp)
    _ ≤ (C.G:ℚ)^(4*r) := by
      rw [← Nat.mul_assoc,pow_mul,pow_mul (C.G:ℚ)]; exact pow_le_pow_left₀ (by positivity) hh r
    _ ≤ _ := le_mul_of_one_le_right (by positivity)
      (by rw [planar_det hl]; exact one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hd.le hl.2.1.le))

theorem square_forward (hl : LetterList D R A) (hf : SquareData A f B)
    (hc : Polygon A C 1) (hg : 4*B^(2*(2*m)) ≤ C.G^4)
    (hw : Forward C (C.vertex C.root) w) :
    let t := evalQ (projections C) (rootColumn C) (squareRow C f) w
    (t = 0 ∧ HitsRow A f) ∨ 1 ≤ t := by
  obtain ⟨_,p,_,hp,hq⟩ := read_planar hc.2.2.2.2.2.1 hw
  dsimp only
  rw [square_eq,eval_out,hq,pair_right,square_ray]
  by_cases hn : pairQ f ((discrete A p).mulVec startLine) = 0
  · exact Or.inl ⟨by rw [hn]; ring,_,hn⟩
  exact Or.inr (boosted_square hl hf hg hp hn)

theorem square_jump (hc : Polygon A C 1) (hf : f 1=1) (hw : ¬ Forward C (C.vertex C.root) w) :
    4 ≤ evalQ (projections C) (rootColumn C) (squareRow C f) w := by
  have hh : 4 ≤ leastValue (asReal (output C (rootColumn C) w)) := (hc.2.2.2.2.2.1 w).1 hw
  have ht := hh.trans (square_lower hf _ (lor_iff.mpr ((by norm_num : (0:ℝ) ≤ 4).trans hh)))
  rw [square_eq,eval_out]
  exact_mod_cast ht

theorem square_split (hl : LetterList D R A) (hf : SquareData A f B)
    (hc : Polygon A C 1) (hg : 4*B^(2*(2*m)) ≤ C.G^4)
    (w : List (Fin h)) :
    let t := evalQ (projections C) (rootColumn C) (squareRow C f) w
    (t = 0 ∧ HitsRow A f) ∨ 1 ≤ t := by
  by_cases hw : Forward C (C.vertex C.root) w
  · exact square_forward hl hf hc hg hw
  exact Or.inr ((by norm_num : (1:ℚ) ≤ 4).trans (square_jump hc hf.2.1 hw))

theorem square_iff (hl : LetterList D R A) (hf : SquareData A f B)
    (hc : Polygon A C 1) (hg : 4*B^(2*(2*m)) ≤ C.G^4) :
    HitsRow A f ↔ ∃ w, evalQ (projections C) (rootColumn C) (squareRow C f) w = 0 := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨w,a,_,he⟩ := read_image hc.1 hc.2.2.1 p
    refine ⟨w,?_⟩
    rw [square_eq,eval_out,he,← ray_start,ray_apply,pair_right,pair_right,square_ray,hp]; ring
  · rintro ⟨w,hw⟩
    rcases square_split hl hf hc hg w with ⟨_,h⟩|h
    · exact h
    linarith

theorem square_pair (ha : FixedData A P) (he : 0 < ε)
    (hl : LetterList D R A) (hf : SquareData A f B)
    (hc : Polygon A (circuit P ε) 1) (hg : 4*B^(2*(2*m)) ≤ P.G^4)
    (w : List (Fin h)) :
    let C := circuit P ε
    let t := evalQ (projections C) (rootColumn C) (squareRow C f)
    2 ≤ t w + t w.reverse := by
  let C := circuit P ε
  let t := evalQ (projections C) (rootColumn C) (squareRow C f)
  have hn (z) : 0 ≤ t z := by
    rcases square_split hl hf hc hg z with h|h
    · exact h.1.ge
    · exact zero_le_one.trans h
  have hi (z : List (Fin h)) (h₁ : Forward C (base P) z) (h₂ : Forward C (base P) z.reverse) :
      t z = 1 := by
    unfold t
    rw [square_eq,eval_out,still_output ha he h₁ h₂,← ray_start,square_ray]
    simp [startLine,pairQ,hf.2.1]
  change 2 ≤ t w+t w.reverse
  by_cases h₁ : Forward C (base P) w
  · by_cases h₂ : Forward C (base P) w.reverse
    · rw [hi w h₁ h₂,hi w.reverse h₂ (by simpa)]; norm_num
    · have hh : 4 ≤ t w.reverse := square_jump hc hf.2.1 h₂
      linarith [hn w]
  have hh : 4 ≤ t w := square_jump hc hf.2.1 h₁
  linarith [hn w.reverse]

theorem square_power (ha : FixedData A P) (he : 0 < ε)
    (hl : LetterList D R A) (hf : SquareData A f B)
    (hc : Polygon A (circuit P ε) 1) (hg : 4*B^(2*(2*m)) ≤ P.G^4) :
    PowerBound (circuit P ε) (squareRow (circuit P ε) f) 1 := by
  apply paired_mean
  intro w
  rw [mul_one]
  exact_mod_cast square_pair ha he hl hf hc hg w

end PolyCircuit
end OpenLoop
end
