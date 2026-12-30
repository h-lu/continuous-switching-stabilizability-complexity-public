module

public import OpenSwitch.Proofs.LetterLine

/-!
Model a guarded projective move by a rational letter and study the small parameter limit.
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

/-- A chart sends the local value z to s + w z / (1 + c z). -/
structure Chart where
  s : ℚ
  w : ℚ
  c : ℚ

def Chart.val (p : Chart) (z : ℚ) := p.s+p.w*z/(1+p.c*z)

def lower (D d : ℚ) (p t : Chart) := t.c*(1+p.c*d)-D*p.c
def upper (D d : ℚ) (p t : Chart) := t.w*(1+p.c*d)+t.s*lower D d p t

def letter (D d H : ℚ) (p t : Chart) : RatMat 2 :=
  (p.w*H)⁻¹ •
    !![upper D d p t, p.w*(t.s*(D-t.c*d)-t.w*d)-p.s*upper D d p t;
      lower D d p t, p.w*(D-t.c*d)-p.s*lower D d p t]

def Moves (M : RatMat 2) (x y : ℚ) : Prop := ∀ v, Line x v → Line y (M.mulVec v)

variable {p t : Chart} {d H z : ℚ}

theorem letter_spec (hw : p.w ≠ 0) (hH : H ≠ 0) (ht : t.w = p.w*H^2)
    (hs : (t.s-p.s)*lower D d p t = p.w*((H-1)*(D-H)+d*(t.c-H^2*p.c))) :
    PlanarSpectrum (letter D d H p t) D := by
  constructor
  · simp [Matrix.trace,Fin.sum_univ_two,letter,upper,ht]
    field_simp
    linear_combination hs
  · simp [Matrix.det_fin_two,letter,upper,lower,ht]
    field_simp
    ring

theorem letter_moves (hD : D ≠ 0) (hw : p.w ≠ 0) (hH : H ≠ 0)
    (hp : 1+p.c*(d+D*z) ≠ 0) (ht : 1+t.c*z ≠ 0) :
    Moves (letter D d H p t) (p.val (d+D*z)) (t.val z) := by
  have h₀ : (letter D d H p t) 1 0*p.val (d+D*z)+(letter D d H p t) 1 1 =
      D*(1+t.c*z)/(H*(1+p.c*(d+D*z))) := by
    simp [letter,lower,Chart.val]
    field_simp; ring
  intro v hv
  apply hv.map
  · rw [h₀]; exact div_ne_zero (mul_ne_zero hD ht) (mul_ne_zero hH hp)
  · rw [h₀]
    simp [letter,upper,lower,Chart.val]
    field_simp; ring

abbrev smallD : Filter ℚ := 𝓝[>] (0 : ℚ)
theorem small_limit : Tendsto (fun x : ℚ => x) smallD (𝓝 (0:ℚ)) := nhdsWithin_le_nhds
theorem small_pos : ∀ᶠ D in smallD, 0 < D := self_mem_nhdsWithin

theorem guard_limit {F : ℚ → RatMat 2} (hR : 4 < R) (hξ : 2*|ξ| < R)
    (hs : ∀ᶠ D in smallD, PlanarSpectrum (F D) D)
    (h₀ : Tendsto (fun D => F D 0 0) smallD (𝓝 1))
    (h₁ : Tendsto (fun D => F D 0 1) smallD (𝓝 (-ξ)))
    (h₂ : Tendsto (fun D => F D 1 0) smallD (𝓝 0))
    (h₃ : Tendsto (fun D => F D 1 1) smallD (𝓝 0)) :
    ∀ᶠ D in smallD, Guards D R ξ (F D) := by
  have ha := (h₀.sub_const 1).abs.add (h₂.abs.const_mul R)
  have hb := (h₁.add_const ξ).abs.add (h₃.abs.const_mul R)
  simp only [sub_self,neg_add_cancel,abs_zero,mul_zero,add_zero] at ha hb
  have : 0 < R := by linarith
  filter_upwards [small_pos,hs,ha.eventually (gt_mem_nhds (by positivity : (0:ℚ) < 1/(4*R))),
    hb.eventually (gt_mem_nhds (by norm_num : (0:ℚ)<1/8))] with D hd he h₁' h₂'
  exact guards_of_close hd.ne' hR hξ he h₁'.le h₂'.le

theorem affine_limit {F : ℚ → ℚ} (hR : 4 < R) (hξ : 2*|ξ| < R)
    (hf : Tendsto F smallD (𝓝 (-ξ))) :
    ∀ᶠ D in smallD, Guards D R ξ (affineLetter D (F D)) :=
  guard_limit (F := fun D => affineLetter D (F D)) hR hξ
    (Eventually.of_forall fun _ => affine_spec _ _) tendsto_const_nhds hf tendsto_const_nhds small_limit

end Letters
end OpenLoop
end
