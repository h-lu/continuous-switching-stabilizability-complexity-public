module

public import OpenSwitch.Proofs.LiftPhysical

/-! Similarity preserves the word semantics, including the choice of clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

structure InversePair (S T : Mat d) : Prop where
  st : S*T = 1
  ts : T*S = 1

theorem Lift.pair (d : ℕ) : InversePair (S d) (T d) := ⟨ST d,TS d⟩

def changeBy (S T : Mat d) (w : Word d) := w.map fun a => (a.1,S*a.2*T)

@[simp] theorem elapsed_change (S T : Mat d) (w : Word d) :
    elapsed (changeBy S T w) = elapsed w := by simp [changeBy,elapsed,Function.comp_def]

@[simp] theorem length_change (S T : Mat d) (w : Word d) :
    (changeBy S T w).length = w.length := by simp [changeBy]

variable {S T : Mat d} {D L : Family m d} {B : Mat d} {c : Timing} {a : Control} {w : Word d}

theorem mix_conjugate (h : ∀ i, L i = S * D i * T) (p : Vec m) :
    mix L p = S * mix D p * T := by
  simp only [mix,h,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

theorem Allowed.conjugate (h : ∀ i, L i = S * D i * T) (hb : Allowed D a B) :
    Allowed L a (S * B * T) := by
  cases a with
  | listed =>
    obtain ⟨i,rfl⟩ := hb
    exact ⟨i,(h i).symm⟩
  | hull =>
    obtain ⟨p,hp,rfl⟩ := hb
    exact ⟨p,hp,(mix_conjugate h p).symm⟩

theorem Legal.change (h : ∀ i, L i = S * D i * T) (hw : Legal D a c w) :
    Legal L a c (changeBy S T w) := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  exact ⟨(hw x hx).1,(hw x hx).2.conjugate h⟩

namespace InversePair
variable (P : InversePair S T)
include P

theorem symm : InversePair T S := ⟨P.ts,P.st⟩
theorem unit : IsUnit S := ⟨⟨S,T,P.st,P.ts⟩,rfl⟩

theorem undo (B : Mat d) : T * (S*B*T) * S = B := by
  rw [← mul_assoc,← mul_assoc,P.ts,one_mul,mul_assoc,P.ts,mul_one]

theorem undo_family (h : ∀ i, L i = S*D i*T) : ∀ i, D i = T*L i*S :=
  fun i => by rw [h,P.undo]

theorem mul (A B : Mat d) : S*A*T * (S*B*T) = S*(A*B)*T := by
  rw [mul_assoc (S*A) T,← mul_assoc T,← mul_assoc T,P.ts,one_mul,← mul_assoc,mul_assoc S]

theorem exp (B : Mat d) (t : ℝ) : flow (S*B*T) t = S * flow B t * T := by
  rw [flow,flow,← smul_mul_assoc,← mul_smul_comm,← Matrix.inv_eq_left_inv P.ts,
    Matrix.exp_conj S _ P.unit]

theorem spectrum_eq (B : Mat d) : eig (S*B*T) = eig B := by
  rw [eig_def,eig_def,map_mul,map_mul]
  let U : (CMat d)ˣ := ⟨complexify S,complexify T,by rw [← map_mul,P.st,map_one],
    by rw [← map_mul,P.ts,map_one]⟩
  exact spectrum.units_conjugate (u := U)

theorem abscissa_eq (B : Mat d) : abscissa (S*B*T) = abscissa B := by
  rw [abscissa,P.spectrum_eq]; rfl

theorem radius_eq (B : Mat d) : radius (S*B*T) = radius B := by
  rw [radius,P.spectrum_eq]; rfl

theorem end_change (w : Word d) : endpoint (changeBy S T w) = S * endpoint w * T := by
  induction w with
  | nil => simp [changeBy,P.st]
  | cons a w ih =>
    change endpoint ((a.1,S*a.2*T)::changeBy S T w) = _
    rw [endpoint_cons,endpoint_cons,ih]
    exact (congrArg (S * endpoint w * T * ·) (P.exp a.2 a.1)).trans (P.mul _ _)

theorem gain_eq (B : Mat d) (u f : Vec d) :
    gain (Matrix.vecMul f T) (S*B*T) (S.mulVec u) = gain f B u := by
  rw [gain_dot,gain_dot,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,P.undo]

theorem good [NeZero d] (h : ∀ i, L i = S * D i * T) (hw : GoodPeriod D a c w) :
    GoodPeriod L a c (changeBy S T w) := by
  apply ((hw.1.change h).period_iff (by rw [elapsed_change]; exact hw.pos)).mpr
  rw [P.end_change,P.radius_eq]
  exact hw.radius_lt

theorem stable [NeZero d] (hm : 0 < m) (hc : ValidClock c) (h : ∀ i, L i = S * D i * T)
    (hs : Stable D a c) : Stable L a c := by
  obtain ⟨w,hw,ht,hr⟩ := (stable_iff_radius hm hc).mp hs
  exact (P.good h ((hw.period_iff ht).mpr hr)).stable

theorem stable_iff [NeZero d] (hm : 0 < m) (hc : ValidClock c)
    (h : ∀ i, L i = S * D i * T) : Stable L a c ↔ Stable D a c :=
  ⟨P.symm.stable hm hc (P.undo_family h),P.stable hm hc h⟩

end InversePair
end OpenLoop
end
