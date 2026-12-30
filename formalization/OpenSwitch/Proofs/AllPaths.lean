module

public import OpenSwitch.Proofs.WalkBound

/-!
Control arbitrary paths by splitting at jumps, then choose the rational scale for a prescribed
loss.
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

variable {w : List (Fin h)} {ε L : ℚ} {R : ℝ}

theorem jump_step (hl : 0 < R) (hb : Large P ε R) (hn : j ≠ P.vertex s)
    (hh : ¬ NextVertex j (P.vertex s)) :
    Expands (realMat (crossRead P s j ε)) R := by
  intro X hx
  have ht := hb s j hn hh _ hx
  exact ⟨lor_iff.mpr ((mul_nonneg hl.le (lor_time hx)).trans ht),ht.trans (least_le _),
    (mul_le_mul_of_nonneg_left (least_le _) hl.le).trans ht⟩

theorem all_bound (ha : FixedData A P) (hd : Doubles A P.G) (he : 0 < ε)
    (hl : 0 < R) (hk : 1 ≤ R * (shrink P:ℝ)) (hb : Large P ε R) (j : Fin n) (w : List (Fin h)) :
    Expands (realMat (value P ε j w)) (shrink P) ∧
    (¬ Walk P j w → ∀ X, Lorentz X → (shrink P:ℝ)*(R*((shrink P:ℝ)*X 0)) ≤
      leastValue ((realMat (value P ε j w)).mulVec X)) := by
  have hp := (shrink_pos P).le
  induction w using WellFounded.induction (measure (List.length (α := Fin h))).wf generalizing j with
  | h w ih =>
    by_cases hw : Walk P j w
    · exact ⟨walk_bound ha hd he hw,fun h => (h hw).elim⟩
    obtain ⟨u,s,z,rfl,hu,hn,hh,hlt⟩ := split_bad hw
    have hx := (ih z hlt (P.vertex s)).1
    have hg := walk_bound ha hd he hu
    have hj := jump_step hl hb hn hh
    rw [value_append,value,realMat_mul,realMat_mul]
    refine ⟨((hx.mul hj hp).mul hg (mul_nonneg hp hl.le)).mono
      (by rw [mul_assoc]; exact le_mul_of_one_le_right hp hk),?_⟩
    intro _ X hX
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    obtain ⟨hnx,hnt,_⟩ := hg _ hX
    have hm := hb s _ hn hh _ hnx
    have hy := (hj _ hnx).1
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hnt hl.le).trans hm) hp).trans
      (hx _ hy).2.2

def price (P : Preset m n h) (L : ℚ) := |L| + (shrink P)⁻¹ + 4/(shrink P^2*startTime P)

def fitted (P : Preset m n h) (L : ℚ) := fitSize P (price P L)

theorem fitted_pos (P : Preset m n h) (L : ℚ) : 0 < fitted P L := (fit_bound P _).1

theorem price_spec (ha : FixedData A P) (L : ℚ) :
    (L:ℝ) ≤ price P L ∧ 0 < (price P L:ℝ) ∧ 1 ≤ (price P L:ℝ) * shrink P ∧
      4 ≤ (shrink P:ℝ)*((price P L:ℝ)*((shrink P:ℝ)*startTime P)) := by
  have hp := shrink_pos P
  have ht := start_pos ha
  have h₁ : 0 < (shrink P:ℝ)⁻¹ := by positivity
  have h₂ : 0 < 4/((shrink P:ℝ)^2*startTime P) := by positivity
  have h₃ := le_abs_self (L:ℝ)
  refine ⟨?_,?_,(div_le_iff₀ hp).mp ?_,?_⟩
  · unfold price; push_cast; linarith
  · unfold price; push_cast; positivity
  · unfold price; push_cast; rw [one_div]; linarith [abs_nonneg (L:ℝ)]
  · rw [show (shrink P:ℝ)*((price P L:ℝ)*((shrink P:ℝ)*startTime P)) =
        (price P L:ℝ)*((shrink P:ℝ)^2*startTime P) by ring]
    apply (div_le_iff₀ (by positivity)).mp
    unfold price; push_cast; linarith [abs_nonneg (L:ℝ)]

theorem fitted_bounds (ha : FixedData A P) (hl : 0 < R) (hle : R ≤ (L:ℝ)) :
    JumpBounds (circuit P (fitted P L)) R :=
  bounds ha (fitted_pos _ _) hl ((large_fit P ha _).mono (hle.trans (price_spec ha L).1))

theorem bad_output (ha : FixedData A P) (hd : Doubles A P.G) (L : ℚ) (hx : Lorentz X)
    (ht : (startTime P:ℝ) ≤ X 0) (hw : ¬ Walk P j w) :
    4 ≤ leastValue ((realMat (value P (fitted P L) j w)).mulVec X) := by
  obtain ⟨_,hl,hk,hf⟩ := price_spec ha L
  have hh := (all_bound ha hd (fitted_pos P L) hl hk (large_fit P ha _) j w).2 hw _ hx
  have hp := (shrink_pos P).le
  exact hf.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hp) hl.le) hp).trans hh)

theorem paths_base (ha : FixedData A P) (hd : Doubles A P.G) (L : ℚ) :
    let C := circuit P (fitted P L)
    PathsFrom A C (base P) (rootColumn C) := by
  intro C w
  constructor
  · intro hw
    dsimp only [C,rootColumn]
    rw [read_stored]
    exact bad_output ha hd L lor_stored (start_base ha) (mt forward_iff.mpr hw)
  intro hw
  obtain ⟨r,hr,hp,hq⟩ := (selected ha (fitted_pos P L)).2.1 w hw
  refine ⟨r,_,?_,hp,?_⟩
  · rw [ite_eq_right (show base P ≠ C.pre from (pre_ne ha.2.2.2.1).symm),add_zero]; exact hr
  · dsimp only [rootColumn,C]
    rw [Matrix.mulVec_mulVec,← real_mulVec]
    exact hq _

theorem paths_pre (ha : FixedData A P) (hd : Doubles A P.G) (L : ℚ) :
    let C := circuit P (fitted P L)
    PathsFrom A C P.pre (priorColumn C) := by
  intro C w
  constructor
  · intro hw
    dsimp only [C]
    rw [prior_stored ha (fitted_pos P L),read_stored]
    exact bad_output ha hd L (start_pre ha).1 (start_pre ha).2 (mt forward_iff.mpr hw)
  intro hw
  obtain ⟨r,hr,hp,hq⟩ := (selected ha (fitted_pos P L)).2.2 w hw
  exact ⟨r,_,by rw [ite_eq_left (show P.pre = C.pre from rfl)]; exact hr,hp,hq⟩

theorem polygon (ha : FixedData A P) (hd : Doubles A P.G) (hl : 0 < R) (hle : R ≤ (L:ℝ)) :
    Polygon A (circuit P (fitted P L)) R :=
  have he := fitted_pos P L
  have hh := prior_cancel ha he
  ⟨ha.1,fitted_bounds ha hl hle,actions ha he hd,hh.1,hh.2,paths_base ha hd L,paths_pre ha hd L⟩

end PolyCircuit
end OpenLoop
end
