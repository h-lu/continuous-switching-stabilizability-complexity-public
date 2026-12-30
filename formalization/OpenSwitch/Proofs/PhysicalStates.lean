module

public import OpenSwitch.Proofs.FixedLetters

/-!
Locate an encoded program configuration and follow the letters implementing a legal arc.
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

abbrev Visit (G : Program h DigitOp) (p : Fin h) (z : FractionZ) :=
  Reaches G digitMove (periodic 1) p z
abbrev Here (p : Fin h) (z : FractionZ) (x : ℚ) := Visit G p z ∧ Value S.P z x
abbrev Ordinary (r v : ℚ) :=
  ∃ p z x, S.Here p z x ∧ r = shift p+Digit.digit z ∧ v = shift p+x
abbrev Check (j : ℕ) (r v : ℚ) :=
  ∃ n l, Terminal G n ∧ l < n ∧ l < j ∧
    r = compareAt+paired n j l ∧ v = compareAt+total S.P n j l
def State (j : ℕ) (r v : ℚ) := (r=0 ∧ v=0) ∨ S.Ordinary r v ∨ S.Check j r v

include S in
theorem legal (hz : Visit G p z) : Digit.Small z := by
  have h := S.graph.2.2 _ _ hz
  exact ⟨h.1,h.2.1⟩

theorem represented (hz : Visit G p z) :
    ∃ x, Value S.P z x ∧ Near (Digit.digit z) x ∧ |x| ≤ 4 :=
  value_exists (S.legal hz) (S.graph.2.2 _ _ hz).2.2.1 S.pp S.plt.le S.weight

theorem local_here (hz : S.Here p z x) :
    Near (Digit.digit z) x ∧ |x| ≤ 4 := by
  obtain ⟨y,hy,ht⟩ := S.represented hz.1
  exact (hy.eq hz.2) ▸ ht

theorem initial : S.Here G.initial (periodic 1) (code S.P 1) :=
  ⟨.refl,period_value S.pp S.plt (by decide)⟩

theorem terminal (hz : S.Here G.terminal z x) :
    ∃ n, Terminal G n ∧ x = code S.P n := by
  obtain ⟨n,hn,he⟩ := (S.graph.2.2 _ _ hz.1).2.2.2 rfl
  exact ⟨n,⟨hn,_,hz.1,he⟩,(hz.2.change he).eq (period_value S.pp S.plt (by omega))⟩

include S in
theorem marker (hz : Visit G G.terminal z) : Digit.digit z = 0 := by
  obtain ⟨n,hn,he⟩ := (S.graph.2.2 _ _ hz).2.2.2 rfl
  exact (Digit.eq_digit he).trans (Digit.cc_D (by omega : 0 < n-1))

theorem locate (r v : ℚ) (hs : S.State j r v) : Site (region h) r ∧ Near r v := by
  rcases hs with ⟨rfl,rfl⟩|⟨p,z,x,hz,rfl,rfl⟩|⟨n,l,ht,hn,hj,rfl,rfl⟩
  · exact ⟨⟨by simp; linarith [region_ge h],0,by simp⟩,by norm_num [Near]⟩
  · exact ⟨shift_site _ _ (S.legal hz.1).2,by simpa [Near] using (S.local_here hz).1⟩
  · constructor
    · rcases paired_bounds n j l with he|he|he <;> rw [he]
      · exact ⟨le_trans (by norm_num [compareAt]) (region_ge h),-10,by norm_num [compareAt]⟩
      · exact ⟨le_trans (by norm_num [compareAt]) (region_ge h),-9,by norm_num [compareAt]⟩
      · exact ⟨le_trans (by norm_num [compareAt]) (region_ge h),-8,by norm_num [compareAt]⟩
    · simpa [Near] using (total_bound S.pp S.ps hn hj).1

theorem state_cases (hs : S.State j s x) :
    (s=0 ∧ x=0) ∨ (7 ≤ s ∧ S.Ordinary s x) ∨
      ((s=compareAt ∨ s=compareAt+1 ∨ s=compareAt+2) ∧ S.Check j s x) := by
  rcases hs with ha|ha|ha
  · exact Or.inl ha
  · refine Or.inr (Or.inl ⟨?_,ha⟩)
    obtain ⟨p,z,x,hz,rfl,_⟩ := ha
    have he : |(Digit.digit z : ℚ)| ≤ 3 := by exact_mod_cast (S.legal hz.1).2
    linarith [abs_le.mp he,(shift_bound p).1]
  · refine Or.inr (Or.inr ⟨?_,ha⟩)
    obtain ⟨n,l,_,_,_,rfl,_⟩ := ha
    rcases paired_bounds n j l with he|he|he <;> simp [he]

theorem ordinary {e : ℤ} (he : |e| ≤ 3) (hs : S.State j (shift p+e) x) :
    ∃ z v, S.Here p z v ∧ Digit.digit z = e ∧ x = shift p+v := by
  have hn : 7 ≤ shift p+e := by
    have ht : |(e:ℚ)| ≤ 3 := by exact_mod_cast he
    linarith [abs_le.mp ht,(shift_bound p).1]
  rcases S.state_cases hs with ⟨hh,_⟩|⟨_,r,z,v,hz,hr,rfl⟩|⟨hh,_⟩
  · linarith
  · obtain ⟨rfl,rfl⟩ := shift_inj he (S.legal hz.1).2 hr
    exact ⟨_,_,hz,rfl,rfl⟩
  · unfold compareAt at hh; rcases hh with h|h|h <;> linarith

theorem action (i : Arc G) (hz : S.Here (fromArc i) z x)
    {t : FractionZ}
    (ht : digitMove (opArc i) z t) :
    ∃ y, S.Here (toArc i) t y ∧ Crossing (S.base (.inl i))
      (position G (.inl i)) (S.g (.inl i)) (shift (fromArc i)+x) (shift (toArc i)+y) := by
  have hs : Visit G (toArc i) t :=
    Relation.ReflTransGen.tail hz.1 ⟨_,G.arcs.get_mem i.1,ht⟩
  obtain ⟨y,hy,_,hb⟩ := S.represented hs
  have hh : Digit.GoodOp (opArc i) := S.graph.2.1 _ (G.arcs.get_mem i.1)
  exact ⟨y,⟨hs,hy⟩,(S.arc i).goes x y (by exact_mod_cast i.2)
    (value_move (opArc i) hh hz.2 hy (S.bound i) hb ht)⟩

theorem advance_arc (i : Arc G) (ha : S.State j (position G (.inl i)) x) :
    ∃ y, Crossing (S.base (.inl i)) (position G (.inl i)) (S.g (.inl i)) x y ∧
      Base (S.State j) y := by
  obtain ⟨z,v,hz,he,rfl⟩ := S.ordinary i.2 ha
  have hh : Digit.GoodOp (opArc i) := S.graph.2.1 _ (G.arcs.get_mem i.1)
  obtain ⟨t,ht⟩ := Digit.del_exists (opArc i).a.divX (opArc i).b.divX (S.legal hz.1).1 he
  change digitMove (Digit.op _ _ _) _ _ at ht
  rw [← pol_op (opArc i) hh] at ht
  obtain ⟨y,hy,hc⟩ := S.action i hz ht
  exact ⟨_,hc,_,Or.inr (Or.inl ⟨_,_,_,hy,rfl,rfl⟩)⟩

end Equipment

end Letters
end OpenLoop
end
