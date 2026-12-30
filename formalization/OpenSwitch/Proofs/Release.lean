module

public import OpenSwitch.Proofs.Alphabet

/-!
Show that the release letter distinguishes a terminal hit from the separated failure case.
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

theorem attain (j : ℕ) (hz : Visit G p z) :
    ∃ x, Value S.P z x ∧ Reach (S.table j) (shift p+x) := by
  have hmain (a : Fin h × FractionZ) (hs : Visit G a.1 a.2) :
      ∃ x, Value S.P a.2 x ∧ Reach (S.table j) (shift a.1+x) := by
    change Relation.ReflTransGen _ _ a at hs
    induction hs with
    | refl =>
      exact ⟨_,S.initial.2,(Reach.zero _).next (S.tab_mem j (.inl 2)) S.start_move⟩
    | @tail a b hstep hb ih =>
      obtain ⟨x,hx,hw⟩ := ih
      obtain ⟨op,hop,he⟩ := hb
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hop
      have ht : Digit.digit a.2 = op.digit := he.2.1
      have hd : |(opAt G i).digit| ≤ 3 := by
        unfold opAt; rw [hi]; exact ht ▸ (S.legal (p := a.1) (z := a.2) hstep).2
      let e : Arc G := ⟨i,hd⟩
      have h₁ : fromArc e = a.1 := congrArg Prod.fst hi
      have h₂ : toArc e = b.1 := congrArg (fun p => p.2.2) hi
      have h₃ : opArc e = op := congrArg (fun p => p.2.1) hi
      have ht' : S.Here (fromArc e) a.2 x := by rw [h₁]; exact ⟨hstep,hx⟩
      obtain ⟨y,hy,hc⟩ := S.action e ht' (t := b.2) (by rw [h₃]; exact he)
      rw [h₁,h₂] at hc
      exact ⟨y,hy.2,hw.packet (fun i => by simpa using S.get j (.inl e) trivial i) hc⟩
  exact hmain (p,z) hz

theorem reach_target (j : ℕ) (ht : Terminal G n) :
    Reach (S.table j) (shift G.terminal+code S.P n) := by
  obtain ⟨hn,z,hz,he⟩ := ht
  obtain ⟨x,hx,hw⟩ := S.attain j hz
  rw [((hx.change he).eq (period_value S.pp S.plt (by omega))).symm]
  exact hw

theorem check_line (ht : Terminal G j) {l : ℕ} (hl : 0 < l) (hj : l < j) :
    Reach (S.table j) (compareAt+total S.P j j l) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : l=0
    · subst l
      exact (S.reach_target _ ht).packet
        (fun i => by simpa using S.get j (.inr 0) ht.1 i) (S.start_check ht.1 ht.1)
    exact (ih (by omega) (by omega)).packet
      (fun i => by simpa using S.get j (.inr 1) ht.1 i) (S.roll_check hj hj)

theorem reach_out (ht : Terminal G j) (δ : ℚ) :
    Reach (release S.D (S.c j) δ (S.table j)) δ := by
  have hj := ht.1
  have hw := (S.check_line ht (l := j-1) (by omega) (by omega)).packet
    (fun i => by simpa using S.get j (.inr 2) hj i) (S.end_check hj)
  let A := release S.D (S.c j) δ (S.table j)
  have hh : Reach A (finishAt+2*code S.P j) := by
    obtain ⟨w,hw⟩ := hw
    exact ⟨w.map Fin.castSucc,by simpa [A,release,appendMode,discrete,Function.comp_def] using hw⟩
  apply hh.next (M := S.Out j δ) ⟨Fin.last _,by simp [A,release,Out,appendMode]⟩
  intro v hv
  exact hv.affine S.positive.ne' (by unfold c; ring)

theorem avoid (hj : ¬ Terminal G j) {A : Table m 2} (ha : S.Catalog A j)
    (w : List (Fin m)) :
    let y := (discrete A w).mulVec startLine
    y 0 = 0 ∨ 2*|y 1| ≤ |y 0| := by
  intro y
  have hp := S.protocol hj
  rcases hp.outcome (hp.products ha w) with hf|⟨x,hx,hb|hl⟩
  · exact Or.inr ((mul_le_mul_of_nonneg_right (show 2 ≤ S.R by linarith [S.rd])
      (abs_nonneg _)).trans hf.2)
  · obtain ⟨s,hs⟩ := hb
    rcases S.state_cases hs with ⟨_,rfl⟩|⟨ht,_⟩|⟨ht,_⟩
    · exact Or.inl (by simpa using hx.2)
    · exact Or.inr (hx.far ((hp.localize _ _ hs).2.large (by linarith [le_abs_self s]))).2
    · apply Or.inr
      apply (hx.far ((hp.localize _ _ hs).2.large _)).2
      rcases ht with rfl|rfl|rfl <;> norm_num [compareAt]
  · exact Or.inr (hx.far (by linarith [region_ge h] : 2 ≤ |x|)).2

theorem separated (hj : 2 ≤ j) {δ : ℚ} (hd : 0 < δ) (hd' : δ ≤ 1/2)
    {e : ℕ} (he : Halt e ↔ Terminal G j) :
    Separated (release S.D (S.c j) δ (S.table j)) δ e :=
  ⟨fun hh => S.reach_out (he.mp hh) δ,
    fun hh => S.avoid (he.not.mp hh) (S.catalog_release hj hd hd')⟩

end Equipment

end Letters
end OpenLoop
end
