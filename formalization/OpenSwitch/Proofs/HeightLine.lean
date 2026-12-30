module

public import OpenSwitch.Proofs.Release

/-!
Classify target hits in the fixed planar alphabet and control the height of the varying row.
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

abbrev target (n : ℕ) := shift G.terminal+code S.P n
def row (n : ℕ) : QVec 2 := ![-1/S.target n,1]

theorem target_bounds (hn : 2 ≤ n) : 1 ≤ S.target n ∧ S.target n ≤ S.R := by
  unfold target
  constructor <;> linarith [abs_le.mp (S.code_tiny hn),shift_bound G.terminal,
    S.addr.outside,region_ge h]

theorem row_bounds (hn : 2 ≤ n) :
    S.row n 0 < 0 ∧ S.row n 1 = 1 ∧ |S.row n 0| ≤ 1 := by
  have ht : 0 < S.target n := by linarith [(S.target_bounds hn).1]
  refine ⟨div_neg_of_neg_of_pos (by norm_num) ht,rfl,?_⟩
  change |(-1:ℚ)/S.target n| ≤ 1
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]; norm_num
  exact (S.target_bounds hn).1

theorem row_pair (hn : 2 ≤ n) (v : QVec 2) :
    S.target n * pairQ (S.row n) v = -(v 0 - S.target n*v 1) := by
  have ht : 0 < S.target n := by linarith [(S.target_bounds hn).1]
  simp [pairQ,Fin.sum_univ_two,row]
  field_simp; ring

def Away (s : ℚ) (v : QVec 2) := v ≠ 0 ∧ 1/2*|v 1| ≤ |v 0-s*v 1|

theorem away_line (hv : Line x v) (hs : 1/2 ≤ |x-s|) : Away s v :=
  ⟨hv.nonzero,by rw [hv.2,← sub_mul,abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)⟩

theorem classify (w : List (Fin (size G))) :
    let v := (discrete (S.table 0) w).mulVec startLine
    Away (shift G.terminal) v ∨ ∃ n, Terminal G n ∧ Line (S.target n) v := by
  intro v
  have hp := S.protocol (j := 0) (by rintro ⟨h,_⟩; omega)
  rcases hp.outcome (hp.products (S.catalog 0) w) with hf|⟨x,hx,hb|hm⟩
  · refine Or.inl ⟨hf.1,?_⟩
    have hh := abs_sub_abs_le_abs_sub (v 0) (shift G.terminal*v 1)
    rw [abs_mul] at hh
    have ht : 1/2+|shift G.terminal| ≤ S.R := by
      linarith [(shift_site' G.terminal).1,S.addr.outside,region_ge h]
    have hh' : S.R * |v 1| ≤ |v 0| := hf.2
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (v 1))]
  · obtain ⟨r,hr⟩ := hb
    by_cases he : r = shift G.terminal
    · subst r
      have ht : S.State 0 (shift G.terminal+((0:ℤ):ℚ)) x := by simpa using hr
      obtain ⟨z,y,hz,_,rfl⟩ := S.ordinary (by decide) ht
      obtain ⟨n,hn,h⟩ := S.terminal hz
      exact Or.inr ⟨n,hn,by rw [h] at hx; exact hx⟩
    obtain ⟨hs,hn⟩ := hp.localize _ _ hr
    exact Or.inl (away_line hx (hn.wrong (hs.sep (shift_site' _) he)))
  · exact Or.inl (away_line hx (by linarith [(shift_site' G.terminal).1, abs_sub_abs_le_abs_sub x (shift G.terminal)]))

theorem limit_ne (w : List (Fin (size G))) :
    let v := (discrete (S.table 0) w).mulVec startLine
    v 0-shift G.terminal*v 1 ≠ 0 := by
  intro v
  rcases S.classify w with ⟨hv,hh⟩|⟨n,hn,hl⟩
  · intro he
    have ht : 1/2*|v 1| ≤ |v 0-shift G.terminal*v 1| := hh
    rw [he,abs_zero] at ht
    have h₁ := abs_eq_zero.mp (show |v 1| = 0 by linarith [abs_nonneg (v 1)])
    rw [h₁,mul_zero,sub_zero] at he
    apply hv; ext i; fin_cases i
    · exact he
    · exact h₁
  · change Line (shift G.terminal+code S.P n) v at hl
    rw [hl.2,add_mul,add_sub_cancel_left]
    exact mul_ne_zero (code_pos S.pp S.plt (by have := hn.1; omega)).ne' hl.1

theorem hits_iff (hn : 2 ≤ n) : HitsRow (S.table 0) (S.row n) ↔ Terminal G n := by
  have ht : 0 < S.target n := by linarith [(S.target_bounds hn).1]
  constructor
  · rintro ⟨w,hw⟩
    let v := (discrete (S.table 0) w).mulVec startLine
    have he : v 0 = S.target n*v 1 := by
      have hh := S.row_pair hn v
      change pairQ _ v = 0 at hw
      rw [hw] at hh; linarith
    rcases S.classify w with ha|⟨j,hj,hl⟩
    · have hh : 1/2*|v 1| ≤ |v 0-shift G.terminal*v 1| := ha.2
      rw [he,target,add_mul,add_sub_cancel_left,abs_mul] at hh
      have hv : v 1 ≠ 0 := by
        intro he'
        exact S.limit_ne w (show v 0-shift G.terminal*v 1 = 0 by rw [he,he']; ring)
      linarith [le_of_mul_le_mul_right hh (abs_pos.mpr hv),S.code_tiny hn]
    · have hh := hl.eq (show Line (S.target n) v from ⟨hl.1,he⟩)
      unfold target at hh
      have hj' := hj.1
      rcases lt_trichotomy j n with h|h|h
      · linarith [spaced S.pp S.ps (by omega : 0 < j) h,code_pos S.pp S.plt (by omega : 0 < n)]
      · exact h ▸ hj
      · linarith [spaced S.pp S.ps (by omega : 0 < n) h,code_pos S.pp S.plt (by omega : 0 < j)]
  · intro h
    obtain ⟨w,hw⟩ := S.reach_target 0 h
    refine ⟨w,(mul_eq_zero.mp ?_).resolve_left ht.ne'⟩
    rw [S.row_pair hn,hw.2,sub_self,neg_zero]

theorem compare_height (hn : 2 ≤ n) (w : List (Fin (size G))) :
    let v := (discrete (S.table 0) w).mulVec startLine
    pairQ (S.row n) v ≠ 0 →
      |v 0-shift G.terminal*v 1| ≤ 2*S.R*|pairQ (S.row n) v| := by
  intro v he
  have ht : 0 < S.target n := by linarith [(S.target_bounds hn).1]
  have hh : |v 0 - S.target n*v 1| = S.target n * |pairQ (S.row n) v| := by
    rw [← abs_of_pos ht,← abs_mul,S.row_pair hn,abs_neg,abs_of_pos ht]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (S.target_bounds hn).2 (by norm_num : (0:ℚ) ≤ 2)) (abs_nonneg _))
  rw [mul_assoc,← hh]
  rcases S.classify w with ha|⟨j,hj,hl⟩
  · have ha' : 1/2*|v 1| ≤ |v 0-shift G.terminal*v 1| := ha.2
    have hb := abs_sub_abs_le_abs_sub (v 0-shift G.terminal*v 1)
      (code S.P n*v 1)
    rw [sub_sub,← add_mul,abs_mul] at hb
    unfold target
    linarith [abs_nonneg (v 1),mul_le_mul_of_nonneg_right (S.code_tiny hn) (abs_nonneg (v 1))]
  · have hj' := hj.1
    change Line (S.target j) v at hl
    have hne : j ≠ n := by
      rintro rfl
      have hz := mul_ne_zero ht.ne' he
      rw [S.row_pair hn,hl.2,sub_self,neg_zero] at hz
      contradiction
    rw [hl.2,target,target,← sub_mul,← sub_mul,add_sub_cancel_left,add_sub_add_left_eq_sub,
      abs_mul,abs_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_of_pos (code_pos S.pp S.plt (by omega : 0 < j))]
    rcases lt_or_gt_of_ne hne with h|h
    · linarith [spaced S.pp S.ps (by omega : 0 < j) h,le_abs_self (code S.P j-code S.P n)]
    · linarith [spaced S.pp S.ps (by omega : 0 < n) h,neg_le_abs (code S.P j-code S.P n),
        code_pos S.pp S.plt (by omega : 0 < j)]

end Equipment

end Letters
end OpenLoop
end
