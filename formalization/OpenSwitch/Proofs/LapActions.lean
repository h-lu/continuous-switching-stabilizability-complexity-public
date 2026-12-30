module

public import OpenSwitch.Proofs.ClosedTrips

/-!
Realize planar words by completed laps and control the time coordinate on the Lorentz cone.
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

variable {w : List (Fin h)} {ε : ℚ}

theorem root_unit (ha : FixedData A P) (he : 0 < ε)
    (hf : Forward (circuit P ε) (base P) w) (hm : moves (circuit P ε) (base P) w = n) :
    ∃ p, List.Sublist p (List.finRange m++List.finRange m) ∧
    ∀ X, readCircuit (circuit P ε) w X = ((P.G:ℝ)^4) • symAction (discrete A p) X := by
  have hh := forward_iff.mp hf
  rw [move_count] at hm
  obtain ⟨hp,ht⟩ := lap_run ha ((lap_iff ha.2.2.2.1).mpr ⟨hh.march,hm⟩)
  exact ⟨_,hp,fun X => by rw [read_value,hh.value_eq ha he,ht,act_real]⟩

theorem realize_lap (ha : FixedData A P) (he : 0 < ε) {p : List (Fin m)}
    (hp : List.Sublist p (List.finRange m++List.finRange m)) :
    ∃ w, Forward (circuit P ε) (base P) w ∧ moves (circuit P ε) (base P) w=n ∧
      ∀ X, readCircuit (circuit P ε) w X = ((P.G:ℝ)^4) • symAction (discrete A p) X := by
  obtain ⟨w,hw,_,ht⟩ := run_lap ha hp
  have hs := ha.2.2.2.1
  obtain ⟨hm,hl⟩ := (lap_iff hs).mp hw
  have hx := hw.end_eq hs
  obtain ⟨hf,hc,_⟩ := hm.closed (ε := ε) hs hx
  refine ⟨w,hf,hc.trans hl,fun X => ?_⟩
  rw [read_value,value_append,hx,value,value,crossRead,one_mul,show (circuit P ε).V P.root * (circuit P ε).U (base P) = 1 from stay ha ε _,one_mul,
    hm.walk.value_eq ha he,hm.route_eq hs.1,ht,act_real]

theorem actions (ha : FixedData A P) (he : 0 < ε) (hd : Doubles A P.G) :
    CircuitActions A (circuit P ε) := by
  refine ⟨fun w hf hm => ?_,fun p => realize_lap ha he⟩
  obtain ⟨p,hp,ht⟩ := root_unit ha he hf hm
  refine ⟨⟨_,hp,ht⟩,fun X hx => ?_⟩
  rw [ht]
  exact hd _ hp X hx

theorem boost_slot (ha : FixedData A P) (s : Fin h) : IsBoost (slotBoost P s) := by
  obtain ⟨v,θ,hv,ht,hb,_⟩ := ha.2.2.2.2.2 s
  exact ⟨v,θ,hv,ht,hb⟩

theorem factor_ge (ha : FixedData A P) (s : Fin h) : 1 ≤ factor P s := by
  have hg : 1 ≤ (P.G:ℚ) := by exact_mod_cast ha.1.le
  unfold factor
  rcases edge_compatible ha.2.2.2.1 (prev_next (P.vertex s)) with
    ⟨_,_,ha,_⟩|⟨_,ha⟩|⟨_,ha⟩ <;> simp [ha,hg]

def tiny (P : Preset m n h) : ℚ :=
  (1 + ∑ s : Fin h, 2*|slotBoost P s 0 0|)⁻¹

theorem tiny_pos (P : Preset m n h) : 0 < (tiny P:ℝ) := by
  unfold tiny; positivity

theorem tiny_one (P : Preset m n h) : (tiny P:ℝ) ≤ 1 := by
  have hh : 0 ≤ ∑ s, 2*|slotBoost P s 0 0| := by positivity
  rw [tiny,Rat.cast_inv]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ 1+∑ s, 2*|slotBoost P s 0 0| by linarith))

theorem tiny_step (ha : FixedData A P) (s : Fin h) :
    Expands (realMat (operation P s)) (tiny P) := by
  obtain ⟨hp,_,hh⟩ := toll_valid _ (boost_slot ha s)
  have hf : 1 ≤ (factor P s:ℝ) := by exact_mod_cast factor_ge ha s
  rw [operation,realMat_smul]
  apply (hh.smul (zero_le_one.trans hf)).mono
  refine le_trans ?_ (le_mul_of_one_le_left (Rat.cast_nonneg.mpr hp.le) hf)
  have hq := (form_of_boost (boost_slot ha s)).1
  have hb := Finset.single_le_sum (f := fun t => 2*|slotBoost P t 0 0|)
    (fun _ _ => by positivity) (Finset.mem_univ s)
  rw [Rat.cast_le,tiny,toll,one_div]
  exact inv_anti₀ (by positivity) (by linarith [le_abs_self (slotBoost P s 0 0)])

theorem tiny_word (ha : FixedData A P) (w : List (Fin h)) :
    Expands (realMat (discrete (operation P) w)) ((tiny P:ℝ)^w.length) := by
  induction w with
  | nil => simp [one_expands]
  | cons s w ih =>
    rw [disc_cons,realMat_mul,List.length_cons,pow_succ]
    exact ih.mul (tiny_step ha s) (pow_nonneg (tiny_pos P).le _)

theorem lap_expands (ha : FixedData A P) (hd : Doubles A P.G) (hw : Lap P w) :
    Expands (realMat (discrete (operation P) w)) 2 := by
  intro X hx
  obtain ⟨hp,ht⟩ := lap_run ha hw
  refine ⟨(tiny_word ha w _ hx).1,?_⟩
  rw [ht,act_real]; exact hd _ hp X hx

end PolyCircuit
end OpenLoop
end
