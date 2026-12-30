module

public import OpenSwitch.Proofs.ComparisonCode

/-!
Choose distinct locations for all states and arcs of a finite digit program before varying the
target.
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

abbrev opAt (G : Program h DigitOp) (i : Fin G.arcs.length) := (G.arcs.get i).2.1
abbrev Arc (G : Program h DigitOp) := {i : Fin G.arcs.length // |(opAt G i).digit| ≤ 3}
abbrev Edge (G : Program h DigitOp) := Arc G ⊕ Fin 3
abbrev fromArc (i : Arc G) := (G.arcs.get i.1).1
abbrev toArc (i : Arc G) := (G.arcs.get i.1).2.2
abbrev opArc (i : Arc G) := opAt G i.1

def shift (i : Fin h) : ℚ := 10*(i.val+1:ℚ)
def region (h : ℕ) : ℚ := 10*h+24
abbrev compareAt : ℚ := -10
abbrev finishAt : ℚ := -20

def position (G : Program h DigitOp) : Edge G → ℚ
  | .inl i => shift (fromArc i) + (opArc i).digit
  | .inr j => ![shift G.terminal, compareAt,compareAt+2] j

theorem shift_bound (i : Fin h) : 10 ≤ shift i ∧ shift i+4 ≤ region h := by
  have hi : (i.val:ℚ) < h := by exact_mod_cast i.isLt
  unfold shift region
  constructor <;> linarith [Nat.cast_nonneg (α := ℚ) i.val]

theorem shift_site (i : Fin h) (e : ℤ) (he : |e| ≤ 3) :
    Site (region h) (shift i + e) := by
  have hd : |(e:ℚ)| ≤ 3 := by exact_mod_cast he
  have hi := shift_bound i
  exact ⟨abs_le.mpr (by constructor <;> linarith [abs_le.mp hd]),
    (10*(i.val+1:ℤ)+e),by simp [shift]⟩

theorem shift_site' (i : Fin h) : Site (region h) (shift i) := by
  simpa using shift_site i 0 (by decide)

theorem region_ge (h : ℕ) : 20 ≤ region h := by
  unfold region; linarith [Nat.cast_nonneg (α := ℚ) h]

theorem pos_site (G : Program h DigitOp) (e : Edge G) :
    Site (region h) (position G e) := by
  rcases e with i|i
  · exact shift_site _ _ i.2
  · fin_cases i
    · exact shift_site' _
    · exact ⟨le_trans (by norm_num : |compareAt| ≤ 20) (region_ge h),-10,by norm_num [position,compareAt]⟩
    · exact ⟨le_trans (by norm_num : |compareAt+2| ≤ 20) (region_ge h),-8,by norm_num [position,compareAt]⟩

theorem shift_inj {i k : Fin h} {e f : ℤ} (he : |e| ≤ 3) (hf : |f| ≤ 3)
    (hi : shift i + e = shift k + f) : i = k ∧ e = f := by
  have hh : (10*(i.val+1:ℤ)+e : ℤ) = 10*(k.val+1:ℤ)+f := by
    unfold shift at hi
    exact_mod_cast hi
  rw [abs_le] at he hf
  exact ⟨Fin.ext (by omega),by omega⟩

structure Equipment (G : Program h DigitOp) (B : ℕ) where
  D : ℚ
  R : ℚ
  g : Edge G → ℚ
  base : Edge G → Packet
  graph : DigitBounds G B
  addr : Addresses (region h) R (position G) g
  positive : 0 < D
  small : D < 1/64
  scale : R*D ≤ 1/32
  weight : B*D^4 < 1/32
  bound : ∀ i : Arc G, |D^4*twist (opArc i).b D| < 1/8
  arc : ∀ i : Arc G, Spans D R (shift (fromArc i)) (shift (toArc i))
    (opArc i).digit (g (.inl i)) (twist (opArc i).a D) (twist (opArc i).b D) (base (.inl i))
  zeros : Spans D R compareAt compareAt 0 (g (.inr 1)) 0 0 (base (.inr 1))
  twos : Spans D R compareAt finishAt 2 (g (.inr 2)) 0 0 (base (.inr 2))

theorem equip (hG : DigitBounds G B) : Nonempty (Equipment G B) := by
  obtain ⟨R,g,hg⟩ := addresses (region_ge h) (pos_site G)
  have arcs : ∀ᶠ D in smallD, ∀ i : Arc G, ∃ L, Spans D R
      (shift (fromArc i)) (shift (toArc i)) (opArc i).digit (g (.inl i))
      (twist (opArc i).a D) (twist (opArc i).b D) L := by
    apply eventually_all.mpr
    intro i
    exact packet_exists _ _ _ _ hg.radius (hg.bound (.inl i))
      (ev_limit (opArc i).a.divX) (ev_limit (opArc i).b.divX)
  have hz := packet_exists compareAt compareAt 0 (g (.inr 1)) hg.radius
    (by rw [add_zero]; exact hg.bound (.inr 1)) (tendsto_const_nhds (x := 0))
    (tendsto_const_nhds (x := 0))
  have ht := packet_exists compareAt finishAt 2 (g (.inr 2)) hg.radius
    (hg.bound (.inr 2)) (tendsto_const_nhds (x := 0)) (tendsto_const_nhds (x := 0))
  have hb : ∀ᶠ D in smallD, ∀ i : Arc G, |D^4*twist (opArc i).b D| < 1/8 := by
    apply eventually_all.mpr
    intro i
    exact ((small_limit.pow 4).mul (ev_limit (opArc i).b.divX)).abs.eventually
      (gt_mem_nhds (by norm_num))
  have hs : ∀ᶠ D in smallD, 0 < D ∧ D < 1/64 ∧ R*D < 1/32 ∧ B*D^4 < 1/32 := by
    exact small_pos.and ((small_limit.eventually (gt_mem_nhds (by norm_num))).and
      (((small_limit.const_mul R).eventually (gt_mem_nhds (by norm_num))).and
        (((small_limit.pow 4).const_mul (B:ℚ)).eventually (gt_mem_nhds (by norm_num)))))
  obtain ⟨D,⟨hd,hs,hr,hw⟩,hb,ha,⟨Z,hz⟩,Tw,ht⟩ :=
    (hs.and (hb.and (arcs.and (hz.and ht)))).exists
  choose F hF using ha
  exact ⟨⟨D,R,g,Sum.elim F ![Z,Z,Tw],hG,hg,hd,hs,hr.le,hw,hb,hF,hz,ht⟩⟩

namespace Equipment
variable (S : Equipment G B)

abbrev P := S.D^4
theorem pp : 0 < S.P := pow_pos S.positive _
theorem ps : S.P < 1/64 :=
  (pow_le_of_le_one S.positive.le (by linarith [S.small]) (by decide : (4:ℕ) ≠ 0)).trans_lt S.small
theorem plt : S.P < 1 := by linarith [S.ps]
theorem rd : 4 < S.R := S.addr.radius
theorem code_tiny (hj : 2 ≤ j) : |code S.P j| ≤ 1/32 := by
  rw [abs_of_pos (code_pos S.pp S.plt (by omega : 0 < j))]
  linarith [code_small S.pp S.ps hj,S.ps]

end Equipment

end Letters
end OpenLoop
end
