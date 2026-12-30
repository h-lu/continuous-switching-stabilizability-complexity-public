module

public import OpenSwitch.Proofs.ForwardRate
public import OpenSwitch.Proofs.ReturnLie
public import OpenSwitch.Proofs.Squares

/-!
Use one word for the two strict negative readouts and keep the two starting columns distinct on
rejection.

On rejection the two estimates start at different columns. On acceptance the same word must
work for both readouts evaluated at the root. Keeping the inputs separate here is needed later
for the power bound and for the ratio used in the gap construction.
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

variable {C : Circuit n h} {R δ b ε : ℚ} {e : ℕ} {w : List (Fin h)}

abbrev weight (δ : ℚ) := 3*δ^2/4

theorem weight_pos (hd : 0 < δ) : 0 < weight δ := by unfold weight; positivity
theorem weight_bound (hd : 0 < δ) (hu : δ ≤ 1/2) : weight δ ≤ 1/2 := by unfold weight; nlinarith

theorem sign_initial (hc : JumpBounds C 1) (hd : 0 < δ) :
    pairQ (signs C δ false) (rootColumn C) = 0 ∧
    pairQ (signs C δ true) (rootColumn C) = 1 := by
  have he : output C (rootColumn C) [] = ray startLine := by
    rw [ray_start,output,rootColumn,disc_nil,Matrix.mul_one,Matrix.mulVec_mulVec,
      (hc.2.2 C.root).1,Matrix.one_mulVec]
  rw [← initial_eval C,← initial_eval C (signs C δ true),sign_zero_eq,sign_one_eq,eval_out,
    eval_scaled,he,signed_ray,signed_ray]
  simp [startLine,hd.ne']

theorem sign_prior (hc : Polygon A C 1) (hd : 0 < δ) : pairQ (signs C δ true) (priorColumn C) = 1 := by
  have hh := (sign_initial hc.2.1 hd).2
  rw [← hc.2.2.2.2.1,sign_one_eq,pair_left] at hh
  rw [sign_one_eq,pair_left]
  have ht : (C.V C.root).mulVec ((projections C C.root).mulVec (priorColumn C)) =
      (C.V C.root).mulVec (priorColumn C) := by
    rw [projections,Matrix.mulVec_mulVec,← Matrix.mul_assoc,(hc.2.1.2.2 C.root).1,Matrix.one_mul]
  unfold atRoot at hh ⊢
  change _ * (Matrix.vecMul _ _ ⬝ᵥ _) = _ at hh ⊢
  rwa [← Matrix.dotProduct_mulVec,ht,Matrix.dotProduct_mulVec] at hh

theorem successful (hc : Polygon A C 1) (hd : 0 < δ)
    (hl : LetterList D R A) (hs : Separated A δ e) (hh : Halt e) :
    ∃ w, evalQ (projections C) (rootColumn C) (signs C δ false) w < 0 ∧
      evalQ (projections C) (rootColumn C) (signs C δ true) w < 0 := by
  obtain ⟨p,hy,hx⟩ := hs.1 hh
  obtain ⟨w,a,ha,he⟩ := read_image hc.1 hc.2.2.1 p
  have ht : 0 < (discrete A p).det := by
    rw [planar_det hl]; exact pow_pos hl.1 _
  refine ⟨w,?_⟩
  rw [sign_zero_eq,sign_one_eq,eval_out,eval_scaled,he,← ray_start,ray_apply]
  let y := (discrete A p).mulVec startLine
  have hn : 0 < δ^2*y 1^2 := mul_pos (sq_pos_of_pos hd) (sq_pos_of_ne_zero hy)
  have hj : y 0 = δ*y 1 := hx
  simp only [pair_right,signed_ray]
  change a * (_ * (y 0^2 - 2*δ*y 0*y 1 + _)) < 0 ∧
    _ * (a * (_ * (y 0^2 - 2*δ*y 0*y 1 + _))) < 0
  rw [hj]
  constructor
  · exact mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg (inv_pos.mpr ht) (by linarith only [hn]))
  · exact mul_neg_of_pos_of_neg (inv_pos.mpr (weight_pos hd))
      (mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg (inv_pos.mpr ht) (by linarith only [hn])))

theorem signed_lower (hd : 0 < δ) (hu : δ ≤ 1/2) (hb : b ≤ 1/2) (x : QVec 2)
    (hx : x 0=0 ∨ 2*|x 1| ≤ |x 0|) :
    b*(x 0^2+x 1^2) ≤ pairQ (signed δ b) (ray x) := by
  rw [signed_ray]
  rcases hx with hx|hx
  · rw [hx]; ring_nf; exact le_rfl
  have hh : 2*δ*x 0*x 1 ≤ x 0^2/2 := by
    calc
      _ ≤ |2*δ*x 0*x 1| := le_abs_self _
      _ = (2*δ)*(|x 0| *|x 1|) := by rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*δ),mul_assoc]
      _ ≤ 1*(|x 0| *(|x 0|/2)) := by
        gcongr <;> linarith
      _ = _ := by rw [one_mul,← mul_div_assoc,← sq,sq_abs]
  linarith only [hh,mul_le_mul_of_nonneg_right hb (sq_nonneg (x 0))]

theorem rejected_word (hl : LetterList D R A) (hd : 0 < δ) (hu : δ ≤ 1/2)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hs : Separated A δ e) (hh : ¬ Halt e)
    {u : QVec 5} (hp : PathsFrom A C j u) (hw : Forward C j w)
    (ht : b = 0 ∨ asReal storedStart 0 ≤ asReal (output C u w) 0) :
    b ≤ pairQ (signed δ b) (output C u w) := by
  obtain ⟨r,p,_,_,he⟩ := read_planar hp hw
  let a := (C.G:ℚ)^(4*r)*(discrete A p).det⁻¹
  let x := (discrete A p).mulVec startLine
  have ha : 0 ≤ a := by unfold a; rw [planar_det hl]; have := hl.1; positivity
  change output C u w = a • ray x at he
  rw [he,pair_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (signed_lower hd hu hb' _ (hs.2 hh p)) ha)
  rcases ht with rfl|ht
  · simp
  rw [he] at ht
  have hr : (1:ℚ)/2 ≤ a*((x 0^2+x 1^2)/2) := by
    change (((1:ℚ)/2:ℚ):ℝ) ≤ ((a*((x 0^2+x 1^2)/2):ℚ):ℝ) at ht
    exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_left hr hb]

theorem prior_time (ha : FixedData A P) (ht : Doubles A P.G) (he : 0 < ε)
    (hw : Forward (circuit P ε) P.pre w) :
    asReal storedStart 0 ≤ asReal (output (circuit P ε) (priorColumn (circuit P ε)) w) 0 := by
  have hf := forward_iff.mp hw
  rw [output,prior_stored ha he,read_stored,hf.value_eq ha he]
  exact pre_increase ha ht hf.march ((route_end _ _ _).trans (close_end _ _ _))

end PolyCircuit
end OpenLoop
end
