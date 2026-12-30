module

public import OpenSwitch.Proofs.CyclicIndex

/-!
Construct a centrally symmetric rational polygon and explicit supporting forms at its edges.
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

/- The lower chain consists of the successive integral points of a parabola.
   The upper chain is its image under central symmetry. -/

def parabola (m t : ℕ) : QVec 2 := ![2*(t:ℚ)-m,2*t*((t:ℚ)-m)]
def upwards (m t : ℕ) : QVec 2 := ![(m:ℚ)-2*t-1,1]

def pointAt (m t : ℕ) : QVec 2 :=
  if t < m then parabola m t else -parabola m (t-m)
def supportAt (m t : ℕ) : QVec 2 :=
  if t < m then upwards m t else -upwards m (t-m)

abbrev point (i : Fin n) := pointAt (n/2) i.val
abbrev support (i : Fin n) := supportAt (n/2) i.val
abbrev normal (i : Fin n) := support (prev i)

variable {i j k : Fin n}

theorem point_low {m t : ℕ} (ht : t ≤ m) : pointAt m t = parabola m t := by
  rcases ht.eq_or_lt with rfl|h
  · ext i; fin_cases i <;> simp [pointAt,parabola]; ring
  · simp [pointAt,h]

theorem point_opp (hn : 2 ∣ n) (i : Fin n) : point (opp i) = -point i := by
  unfold point pointAt
  rw [opp_val hn]
  split_ifs <;> first | omega | simp [show i.val+n/2-n/2=i.val by omega]

theorem support_opp (hn : 2 ∣ n) (i : Fin n) : support (opp i) = -support i := by
  unfold support supportAt
  rw [opp_val hn]
  split_ifs <;> first | omega | simp [show i.val+n/2-n/2=i.val by omega]

theorem normal_opp (hn : 2 ∣ n) (i : Fin n) : normal (opp i) = -normal i := by
  unfold normal
  rw [next_prev (opp_next (prev_next i)),support_opp hn]

theorem pair_neg (a b c : QVec 2) : pairQ (-a) (-b- -c) = pairQ a (b-c) := by
  simp [pairQ,Fin.sum_univ_two]; ring

theorem low_pair (m j k : ℕ) :
    pairQ (upwards m j) (parabola m k-parabola m j) =
      2*((k:ℚ)-j)*((k:ℚ)-j-1) := by
  simp [pairQ,parabola,upwards,Fin.sum_univ_two]; ring

theorem nonneg_step (j k : ℕ) :
    0 ≤ 2*((k:ℚ)-j)*((k:ℚ)-j-1) := by
  rcases le_or_gt k j with h|h
  · have he : (k:ℚ) ≤ j := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have he : (j:ℚ)+1 ≤ k := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

theorem upper_pair (m j k : ℕ) (hk : k ≤ m) :
    pairQ (upwards m j) (-parabola m k-parabola m j) =
      2*((↑(m-k):ℚ)-j)*((↑(m-k):ℚ)-j-1)+4*k*((m:ℚ)-k) := by
  simp [pairQ,parabola,upwards,Fin.sum_univ_two,Nat.cast_sub hk]; ring

theorem low_edge (hn : 2 ∣ n) (hj : j.val < n/2) :
    pairQ (support j) (point (go j 1)-point j) = 0 ∧
    ∀ k, k ≠ j → k ≠ go j 1 → 0 < pairQ (support j) (point k-point j) := by
  have he : (go j 1).val = j.val+1 := Nat.mod_eq_of_lt (by omega)
  unfold support point
  rw [supportAt,ite_eq_left hj,he,point_low hj.le,point_low (by omega),low_pair]
  refine ⟨by push_cast; ring,?_⟩
  intro k hk hh
  by_cases ha : k.val ≤ n/2
  · rw [point_low ha,low_pair]
    have h₁ : k.val ≠ j.val := fun e => hk (Fin.ext e)
    have h₂ : k.val ≠ j.val+1 := fun e => hh (Fin.ext (e.trans he.symm))
    rcases lt_or_ge k.val j.val with h|h
    · have ht : (k.val:ℚ) < j.val := by exact_mod_cast h
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have ht : (j.val:ℚ)+1 < k.val := by exact_mod_cast (by omega : j.val+1 < k.val)
      exact mul_pos (by linarith) (by linarith)
  · rw [pointAt,ite_eq_right (by omega),upper_pair _ _ _ (by omega)]
    have ht : 0 < (↑(k.val-n/2):ℚ) := by exact_mod_cast (by omega : 0 < k.val-n/2)
    have hu : (↑(k.val-n/2):ℚ) < ↑(n/2) := by exact_mod_cast (by omega : k.val-n/2 < n/2)
    exact add_pos_of_nonneg_of_pos (nonneg_step _ _) (mul_pos (by positivity) (sub_pos.mpr hu))

theorem cyclic_edge (hn : 2 ∣ n) (j : Fin n) :
    pairQ (support j) (point (go j 1)-point j) = 0 ∧
    ∀ k, k ≠ j → k ≠ go j 1 → 0 < pairQ (support j) (point k-point j) := by
  by_cases h : j.val < n/2
  · exact low_edge hn h
  have ht : (opp j).val < n/2 := by rw [opp_val hn,ite_eq_right h]; omega
  have he : go (opp j) 1 = opp (go j 1) := (next_iff.mp (opp_next (next_iff.mpr rfl))).symm
  obtain ⟨ha,hb⟩ := low_edge hn ht
  rw [he,support_opp hn,point_opp hn,point_opp hn,pair_neg] at ha
  refine ⟨ha,fun k hk hk' => ?_⟩
  have hu := hb (opp k) ((opposite hn).injective.ne hk)
    (by rw [he]; exact (opposite hn).injective.ne hk')
  rwa [support_opp hn,point_opp hn,point_opp hn,pair_neg] at hu

theorem point_support (hn : 2 ∣ n) (he : NextVertex j i) :
    pairQ (normal i) (point j - point i) = 0 ∧
    ∀ k, k ≠ i → k ≠ j → 0 < pairQ (normal i) (point k-point i) := by
  have hh := cyclic_edge hn j
  rw [← next_iff.mp he] at hh
  unfold normal; rw [next_prev he]
  have ht (k : Fin n) : pairQ (support j) (point k-point i) =
      pairQ (support j) (point k-point j) - pairQ (support j) (point i-point j) := by
    simp [pairQ,Fin.sum_univ_two]; ring
  exact ⟨by rw [ht,hh.1]; simp [pairQ],fun k hk hk' => by
    rw [ht,hh.1,sub_zero]; exact hh.2 _ hk' hk⟩

end PolyCircuit
end OpenLoop
end
