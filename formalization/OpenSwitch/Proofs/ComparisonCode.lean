module

public import OpenSwitch.Proofs.Itinerary

/-!
Separate coincident and distinct periodic markers by guarded affine operations on a line.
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

variable {P : ℚ} {k j r : ℕ}

def part (P : ℚ) (n r : ℕ) := P^(n-1-r)/(1-P^n)
def total (P : ℚ) (n j r : ℕ) := part P n r+part P j r
def mark (n r : ℕ) : ℚ := if r+1 = n then 1 else 0
def paired (n j r : ℕ) := mark n r+mark j r

theorem part_bound (hp : 0 < P) (hs : P < 1/64) (hn : r < n) :
    |part P n r-mark n r| ≤ 2*P := by
  have ht := pow_le_of_le_one (n := n) hp.le (by linarith) (by omega)
  have hh : 0 < 1-P^n := by linarith
  unfold part mark
  split
  next he =>
    rw [show n-1-r=0 by omega,pow_zero,div_sub' hh.ne',mul_one,
      show 1-(1-P^n)=P^n by ring,abs_div,abs_of_pos hh,abs_of_pos (pow_pos hp _),
      div_le_iff₀ hh]
    nlinarith
  next he =>
    have hx := pow_le_of_le_one (n := n-1-r) hp.le (by linarith) (by omega)
    rw [sub_zero,abs_div,abs_of_pos hh,abs_of_pos (pow_pos hp _),div_le_iff₀ hh]
    nlinarith

theorem total_bound (hp : 0 < P) (hs : P < 1/64) (hn : r < n) (hj : r < j) :
    Near (paired n j r) (total P n j r) ∧ |total P n j r| ≤ 4 := by
  have hh : Near (paired n j r) (total P n j r) := by
    unfold Near total paired
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt (by linarith [part_bound hp hs hn,part_bound hp hs hj])
  have ht : |paired n j r| ≤ 2 := by unfold paired mark; split_ifs <;> norm_num
  exact ⟨hh,by unfold Near at hh; linarith [abs_sub_abs_le_abs_sub (total P n j r) (paired n j r)]⟩

@[simp] theorem total_zero (n j : ℕ) : total P n j 0 = code P n + code P j := by
  simp [total,part,code]

theorem total_succ (hn : r+1 < n) (hj : r+1 < j) :
    total P n j r = P*total P n j (r+1) := by
  have ha (i) (hi : r+1 < i) : part P i r = P*part P i (r+1) := by
    unfold part
    rw [show i-1-r=(i-1-(r+1))+1 by omega,pow_succ',mul_div_assoc]
  rw [total,total,ha n hn,ha j hj,mul_add]

theorem total_end (hp : P < 1 ∧ 0 < P) (hj : 2 ≤ j) :
    total P j j (j-1) = 2+P*(2*code P j) := by
  unfold total part code
  rw [Nat.sub_self,pow_zero]
  · have ht : 0 < 1-P^j := sub_pos.mpr (pow_lt_one₀ hp.2.le hp.1 (by omega))
    field_simp
    rw [show P^j = P*P^(j-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
    ring

theorem paired_bounds (n j r : ℕ) :
    paired n j r = 0 ∨ paired n j r = 1 ∨ paired n j r = 2 := by
  unfold paired mark; split_ifs <;> norm_num

theorem paired_zero (h : paired n j r = 0) (hn : r < n) (hj : r < j) :
    r+1 < n ∧ r+1 < j := by
  unfold paired mark at h; split_ifs at h <;> norm_num at h; omega

theorem paired_two (h : paired n j r = 2) : n = j := by
  unfold paired mark at h; split_ifs at h <;> norm_num at h; omega

theorem connect_simple {d : ℚ} (h : x = d+D^4*y) (hy : |y| ≤ 4) : Connect D d 0 0 x y :=
  ⟨y,by linarith,by simp [h],by simp⟩

theorem affine_guard (hd : 0 < D) (hr : 4 < R) (hξ : 2*|ξ| < R)
    (hc : |x+ξ| ≤ 1/16) (hb : R*D ≤ 1/16) : Guards D R ξ (affineLetter D x) := by
  have : 0 < R := by linarith
  apply guards_of_close hd.ne' hr hξ (affine_spec _ _)
  · simp [affineLetter]; positivity
  · simp [affineLetter,abs_of_pos hd]; linarith

def shiftLetter (D s t z : ℚ) := affineLetter D (D*t-s+z)
def addPacket (D s t k z : ℚ) : Packet :=
  ![shiftLetter D s (s-2*k) z,shiftLetter D (s-2*k) (s-k) 0,
    shiftLetter D (s-k) (s+2*k) 0,shiftLetter D (s+2*k) t 0]

theorem shift_move {t z : ℚ} (hd : D ≠ 0) (he : x+z = D*y) :
    Moves (shiftLetter D s t z) (s+x) (t+y) := by
  intro _ hx
  exact hx.affine hd (by linear_combination he)

theorem add_moves {t k z : ℚ} (hd : 0 < D) (hs : D < 1/64)
    (he : x+z = D^4*y) (hy : |y| ≤ 4) :
    Crossing (addPacket D s t k z) s k (s+x) (t+y) := by
  have small (a : ℚ) {v : ℚ} (hv : |v| ≤ 4) : Near a (a+D*v) ∧ |D*v| ≤ 4 := by
    unfold Near
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hd]
    constructor <;> nlinarith
  have hh := small (s+2*k) hy
  have ht := small (s-k) hh.2
  have hu := small (s-2*k) ht.2
  exact ⟨⟨_,_,_,hu.1,ht.1,hh.1,shift_move hd.ne' (by rw [he]; ring),
    shift_move hd.ne' (by simp),shift_move hd.ne' (by simp),shift_move hd.ne' (by simp)⟩⟩

theorem shift_guard {t z : ℚ} (hd : 0 < D) (hr : 4 < R) (hξ : 2*|s| < R)
    (ht : |t| ≤ R) (hz : |z| ≤ 1/32) (hb : R*D ≤ 1/32) :
    Guards D R s (shiftLetter D s t z) := by
  apply affine_guard hd hr hξ _ (by linarith)
  rw [show D*t-s+z+s=D*t+z by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hd]
  linarith [mul_le_mul_of_nonneg_left ht hd.le]

end Letters
end OpenLoop
end
