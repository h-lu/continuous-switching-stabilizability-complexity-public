module

public import OpenSwitch.Proofs.Products
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Constant generators

An eigenspace of the exponential is invariant under the generator. Restricting
the generator to this space supplies the reverse spectral mapping inclusion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

abbrev CVec (d : ℕ) := Fin d → ℂ

theorem matrix_spectrum_iff {B : CMat d} {z : ℂ} :
    z ∈ spectrum ℂ B ↔ ∃ x : CVec d, x ≠ 0 ∧ B.mulVec x = z • x := by
  rw [← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    exact ⟨x,hx.2,hx.apply_eq_smul⟩
  · rintro ⟨x,hx,h⟩
    have h' : x ∈ Module.End.eigenspace (Matrix.toLin' B) z :=
      Module.End.mem_eigenspace_iff.mpr h
    rw [Module.End.hasEigenvalue_iff]
    intro he
    rw [he] at h'
    exact hx h'

theorem eig_iff {B : Mat d} {z : ℂ} :
    z ∈ eig B ↔ ∃ x : CVec d, x ≠ 0 ∧ (complexify B).mulVec x = z • x :=
  matrix_spectrum_iff

theorem joint_vector {B C : CMat d} {z : ℂ} (hc : Commute B C)
    (hz : z ∈ spectrum ℂ C) :
    ∃ w : ℂ, w ∈ spectrum ℂ B ∧ ∃ x : CVec d, x ≠ 0 ∧
      B.mulVec x = w • x ∧ C.mulVec x = z • x := by
  let V := Module.End.eigenspace (Matrix.toLin' C) z
  have hne : V ≠ ⊥ := by
    rwa [← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum,
      Module.End.hasEigenvalue_iff] at hz
  let : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hrest : ∀ x ∈ V, (Matrix.toLin' B) x ∈ V := by
    intro x hx
    have he : C.mulVec x = z • x := Module.End.mem_eigenspace_iff.mp hx
    apply Module.End.mem_eigenspace_iff.mpr
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.mulVec_mulVec,hc.symm.eq,
      ← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul]
  obtain ⟨w,hw⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' B).restrict hrest)
  obtain ⟨v,hv⟩ := hw.exists_hasEigenvector
  have hv' : (v:CVec d) ≠ 0 := fun hh => hv.2 (Subtype.ext hh)
  have hb : B.mulVec v.val = w • v.val := congrArg Subtype.val hv.apply_eq_smul
  exact ⟨w,matrix_spectrum_iff.mpr ⟨v,hv',hb⟩,v,hv',hb,
    Module.End.mem_eigenspace_iff.mp v.property⟩

theorem exp_mulVec_eigen {B : CMat d} {z : ℂ} {x : CVec d} (h : B.mulVec x = z • x) :
    (NormedSpace.exp B).mulVec x = Complex.exp z • x := by
  let f : CMat d →L[ℂ] CVec d := LinearMap.toContinuousLinearMap
    { toFun := fun M => M.mulVec x
      map_add' := fun M N => Matrix.add_mulVec M N x
      map_smul' := fun a M => Matrix.smul_mulVec a M x }
  let g : ℂ →L[ℂ] CVec d := (1 : ℂ →L[ℂ] ℂ).smulRight x
  have hp (n : ℕ) : f (B^n) = g (z^n) := by
    change (B^n).mulVec x = z^n • x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h,
        smul_smul,pow_succ]
  change f (NormedSpace.exp B) = g (Complex.exp z)
  rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum ℂ,NormedSpace.exp_eq_tsum ℂ,
    f.map_tsum (NormedSpace.expSeries_summable' B),
    g.map_tsum (NormedSpace.expSeries_summable' z)]
  simp only [map_smul,hp]

theorem complexify_exp (B : Mat d) :
    complexify (NormedSpace.exp B) = NormedSpace.exp (complexify B) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  exact NormedSpace.map_exp complexify complexify.toLinearMap.continuous_of_finiteDimensional B

theorem complexify_smul (t : ℝ) (B : Mat d) :
    complexify (t • B) = (t:ℂ) • complexify B := by
  ext
  simp [complexify]

theorem eig_flow (B : Mat d) (t : ℝ) :
    eig (flow B t) = (fun z => Complex.exp (t*z)) '' eig B := by
  rw [flow,eig_def,complexify_exp,complexify_smul,eig_def]
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,x,hx,h₁,h₂⟩ := joint_vector
      (((Commute.refl (complexify B)).smul_right (t:ℂ)).exp_right) hz
    exact ⟨w,hw,smul_left_injective ℂ hx
      ((exp_mulVec_eigen (show ((t:ℂ) • complexify B).mulVec x = (t*w) • x by
        rw [Matrix.smul_mulVec,h₁,smul_smul])).symm.trans h₂)⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,hx,he⟩ := matrix_spectrum_iff.mp hw
    exact matrix_spectrum_iff.mpr ⟨x,hx,exp_mulVec_eigen (by rw [Matrix.smul_mulVec,he,smul_smul])⟩

variable [NeZero d]

theorem abscissa_max (B : Mat d) : IsGreatest (Complex.re '' eig B) (abscissa B) := by
  obtain ⟨z,hz,h⟩ := (eig_compact B).exists_isMaxOn (eig_nonempty B)
    Complex.continuous_re.continuousOn
  have hg : IsGreatest (Complex.re '' eig B) z.re :=
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact h hw⟩
  rwa [abscissa,hg.csSup_eq]

theorem eig_le_abscissa {B : Mat d} {z : ℂ} (hz : z ∈ eig B) : z.re ≤ abscissa B :=
  (abscissa_max B).2 ⟨z,hz,rfl⟩

theorem hurwitz_iff {B : Mat d} : Hurwitz B ↔ abscissa B < 0 := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := (abscissa_max B).1
    exact he ▸ h z hz
  · exact fun h _ hz => (eig_le_abscissa hz).trans_lt h

theorem radius_flow (B : Mat d) {t : ℝ} (ht : 0 ≤ t) :
    radius (flow B t) = Real.exp (t * abscissa B) := by
  obtain ⟨z,hz,he⟩ := (abscissa_max B).1
  rw [radius,eig_flow,← he]
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨_,⟨z,hz,rfl⟩,by simp [Complex.norm_exp]⟩
  · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    simp only [Complex.norm_exp, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((eig_le_abscissa hw).trans_eq he.symm) ht


omit [NeZero d] in
theorem const_coeff (B : Mat d) : Coeff (fun _ => B) ‖B‖ :=
  ⟨aemeasurable_const,norm_nonneg _,fun _ _ => le_rfl⟩

theorem const_growth (B : Mat d) {F : ℝ → Signal d} (hf : Fundamental (fun _ => B) F) :
    growth F = abscissa B := by
  have hs : Step F 1 (flow B 1) := by
    intro n
    simpa using hf.hold (const_coeff B) (show 0 ≤ (n:ℝ)*1 by positivity)
      (le_add_of_nonneg_right zero_le_one) B (fun _ _ => rfl)
  rw [hs.growth_eq zero_lt_one hf (const_coeff B) (radius_pos (flow_unit _ _)),
    radius_flow _ zero_le_one,Real.log_exp,one_mul,div_one]

theorem Allowed.optimal_le (hm : 0 < m) {L : Family m d} {u : Control}
    {B : Mat d} (hb : Allowed L u B) (c : Timing) :
    optimal L u c ≤ abscissa B :=
  (rates_glb hm L u c).1 ⟨_,_,hb.const c,(const_coeff B).fundamental,
    (const_growth B (const_coeff B).fundamental).symm⟩

theorem InHull.optimal_le (hm : 0 < m) {L : Family m d}
    {B : Mat d} (hb : InHull L B) (u : Control) : optimal L u .free ≤ abscissa B := by
  rw [free_optimal hm L u .hull]
  exact Allowed.optimal_le (u := .hull) hm hb _

theorem Static.stable_free (hm : 0 < m) {L : Family m d} (h : Static L) (u : Control) :
    Stable L u .free := by
  obtain ⟨B,hb,hh⟩ := h
  exact (stable_iff_optimal (c := .free) hm trivial).mpr
    ((hb.optimal_le hm u).trans_lt (hurwitz_iff.mp hh))

theorem pieces_one {L : Family m d} {c : Timing} (hc : ValidClock c) :
    Pieces L .hull c 1 ↔ Static L := by
  constructor
  · rintro ⟨w,hw,hl⟩
    have ht := hw.pos
    have hr := hw.radius_lt
    match w with
    | [] => simp at ht
    | [(t,B)] =>
      simp only [elapsed_cons,elapsed_nil,add_zero] at ht
      refine ⟨B,(legal_cons.mp hw.1).1.2,hurwitz_iff.mpr ?_⟩
      rw [endpoint_cons,endpoint_nil,one_mul,radius_flow _ ht.le,Real.exp_lt_one_iff] at hr
      exact neg_of_mul_neg_right hr ht.le
    | _ :: _ :: _ => simp at hl
  · rintro ⟨B,hb,hh⟩
    obtain ⟨t,ht,hd⟩ := Duration.exists_gt hc 0
    have hw : Legal L .hull c [(t,B)] := legal_cons.mpr ⟨⟨hd,hb⟩,legal_nil⟩
    refine ⟨_,(hw.period_iff (by simpa)).mpr ?_,by simp⟩
    rw [endpoint_cons,endpoint_nil,one_mul,radius_flow _ ht.le,Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg ht (hurwitz_iff.mp hh)

end OpenLoop
end
