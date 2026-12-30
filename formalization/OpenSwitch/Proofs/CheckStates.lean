module

public import OpenSwitch.Proofs.PhysicalStates

/-!
Guard each stage of the planar simulation and verify the complete protocol.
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

abbrev add (j : ℕ) :=
  addPacket S.D (shift G.terminal) compareAt (S.g (.inr 0)) (code S.P j)
def packets (j : ℕ) (i : Edge G) :=
  if i = .inr 0 then S.add j else S.base i
def enabled (j : ℕ) : Edge G → Prop
  | .inl _ => True
  | .inr _ => 2 ≤ j

@[simp] theorem packet_left (i : Arc G) (j : ℕ) :
    S.packets j (.inl i) = S.base (.inl i) := by simp [packets]
@[simp] theorem packet_add (j : ℕ) : S.packets j (.inr 0) = S.add j := by simp [packets]
@[simp] theorem packet_zero (j : ℕ) :
    S.packets j (.inr 1) = S.base (.inr 1) := by simp [packets]
@[simp] theorem packet_two (j : ℕ) :
    S.packets j (.inr 2) = S.base (.inr 2) := by simp [packets]

theorem guard_add (hj : 2 ≤ j) :
    Posted S.D S.R (shift G.terminal) (S.g (.inr 0)) (S.add j) := by
  have ha (i : Fin 4) : 2*|place (shift G.terminal) (S.g (.inr 0)) i| < S.R :=
    S.addr.bound (.inr 0) i
  have ht (i : Fin 4) : |place (shift G.terminal) (S.g (.inr 0)) i| ≤ S.R := by
    linarith [ha i,S.rd]
  intro i
  fin_cases i
  · exact shift_guard S.positive S.rd (ha 0) (ht 1) (S.code_tiny hj) S.scale
  · exact shift_guard S.positive S.rd (ha 1) (ht 2) (by norm_num : |(0:ℚ)| ≤ 1/32) S.scale
  · exact shift_guard S.positive S.rd (ha 2) (ht 3) (by norm_num : |(0:ℚ)| ≤ 1/32) S.scale
  · exact shift_guard S.positive S.rd (ha 3)
      (by norm_num [compareAt]; linarith [S.addr.outside,region_ge h] : |compareAt| ≤ S.R)
      (by norm_num : |(0:ℚ)| ≤ 1/32) S.scale

theorem guards (i : Edge G) (hi : enabled j i) :
    Posted S.D S.R (position G i) (S.g i) (S.packets j i) := by
  rcases i with i|i
  · rw [packet_left]; exact (S.arc i).posted
  fin_cases i
  · exact S.guard_add hi
  · simpa [position,packets] using! S.zeros.posted
  · simpa [position,packets] using! S.twos.posted

theorem start_check (hj : 2 ≤ j) (hn : 2 ≤ n) :
    Crossing (S.add j) (shift G.terminal) (S.g (.inr 0))
      (shift G.terminal+code S.P n) (compareAt+total S.P n j 1) := by
  apply add_moves S.positive S.small
  · simpa using (total_succ (P := S.P) (r := 0) hn hj)
  · exact (total_bound S.pp S.ps hn hj).2

theorem roll_check {l : ℕ} (hn : l+1 < n) (hj : l+1 < j) :
    Crossing (S.base (.inr 1)) compareAt (S.g (.inr 1))
      (compareAt+total S.P n j l) (compareAt+total S.P n j (l+1)) := by
  have h₀ := S.zeros.goes (total S.P n j l) _ (by norm_num)
    (connect_simple (d := 0) (by rw [zero_add]; exact total_succ hn hj)
      (total_bound S.pp S.ps hn hj).2)
  simpa using h₀

theorem end_check (hj : 2 ≤ j) :
    Crossing (S.base (.inr 2)) (compareAt+2) (S.g (.inr 2))
      (compareAt+total S.P j j (j-1)) (finishAt+2*code S.P j) := by
  apply S.twos.goes _ _ (by norm_num)
  apply connect_simple (total_end ⟨S.plt,S.pp⟩ hj)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℚ)<2)]
  linarith [S.code_tiny hj]

theorem comparison (d : ℚ) (hd : d = 0 ∨ d = 2) (ha : S.State j (compareAt+d) x) :
    ∃ n l, Terminal G n ∧ l < n ∧ l < j ∧ paired n j l = d ∧ x = compareAt+total S.P n j l := by
  rcases S.state_cases ha with ⟨hh,_⟩|⟨hh,_⟩|⟨_,n,l,ht,hn,hj,he,hx⟩
  · unfold compareAt at hh; rcases hd with hd|hd <;> linarith
  · unfold compareAt at hh; rcases hd with hd|hd <;> linarith
  · exact ⟨n,l,ht,hn,hj,add_left_cancel he.symm,hx⟩

theorem protocol (hj : ¬ Terminal G j) :
    Protocol (region h) S.D S.R (position G) S.g (enabled j) (S.packets j) (S.State j) := by
  refine ⟨S.addr,Or.inl ⟨rfl,rfl⟩,S.locate,S.guards,?_⟩
  rintro (i|i) hi x ha
  · rw [packet_left]
    exact S.advance_arc i ha
  · change 2 ≤ j at hi
    fin_cases i
    · change S.State _ (shift G.terminal) _ at ha
      rw [show shift G.terminal = shift G.terminal+((0:ℤ):ℚ) by simp] at ha
      obtain ⟨z,v,hz,_,rfl⟩ := S.ordinary (by decide) ha
      obtain ⟨n,ht,rfl⟩ := S.terminal hz
      have hn := ht.1
      exact ⟨_,S.start_check hi hn,_,Or.inr (Or.inr ⟨n,1,ht,hn,hi,rfl,rfl⟩)⟩
    · change S.State _ compareAt _ at ha
      obtain ⟨n,l,ht,hn,hj',he,rfl⟩ := S.comparison 0 (.inl rfl) (by simpa using ha)
      obtain ⟨hl,hl'⟩ := paired_zero he hn hj'
      simp only [Fin.mk_one,packet_zero]
      exact ⟨_,S.roll_check hl hl',_,Or.inr (Or.inr ⟨n,l+1,ht,hl,hl',rfl,rfl⟩)⟩
    · obtain ⟨n,_,ht,_,_,he,_⟩ := S.comparison 2 (.inr rfl) ha
      exact (hj (paired_two he ▸ ht)).elim

end Equipment

end Letters
end OpenLoop
end
