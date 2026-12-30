module

public import OpenSwitch.Proofs.Spectral
public import OpenSwitch.Proofs.Shift
/-! Rank-one gains, idempotents and their exact flows. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

@[simp] theorem append_last {K : Type} (L : Fin m → K) (R : K) :
    appendMode L R (Fin.last m) = R := Fin.lastCases_last

@[simp] theorem append_cast {K : Type} (L : Fin m → K) (R : K) (i : Fin m) :
    appendMode L R i.castSucc = L i := Fin.lastCases_castSucc _

theorem realize_append (D : Table m d) (R : RatMat d) :
    realize (appendMode D R) = appendMode (realize D) (realMat R) := by
  funext i; cases i using Fin.lastCases <;> simp [realize]

theorem outer_mul {K : Type} [CommRing K] (u f x : Fin d → K) :
    (outer u f).mulVec x = (f ⬝ᵥ x) • u := by
  ext i
  simp only [outer,Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,
    mul_assoc,← Finset.mul_sum]
  exact mul_comm _ _

theorem outer_row {K : Type} [CommRing K] (u f x : Fin d → K) :
    Matrix.vecMul x (outer u f) = (x ⬝ᵥ u) • f := by
  ext i
  simp only [outer,Matrix.vecMul,dotProduct,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,
    ← mul_assoc,← Finset.sum_mul]

variable {u f : Vec d} {X B : Mat d} {b t : ℝ}

theorem gain_dot (f : Vec d) (X : Mat d) (u : Vec d) :
    gain f X u = f ⬝ᵥ X.mulVec u := rfl

@[simp] theorem gain_one (f u : Vec d) : gain f 1 u = f ⬝ᵥ u := by rw [gain_dot,Matrix.one_mulVec]

@[simp] theorem gain_zero (f u : Vec d) : gain f 0 u = 0 := by simp [gain_dot]

theorem continuous_gain (f u : Vec d) : Continuous (fun X : Mat d => gain f X u) := by
  unfold gain Matrix.mulVec dotProduct
  fun_prop

theorem outer_sandwich (u f : Vec d) (X : Mat d) :
    outer u f * X * outer u f = gain f X u • outer u f := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.smul_mulVec,outer_mul,
    outer_mul,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,gain_dot,smul_smul,mul_comm]

theorem outer_idem (h : gain f 1 u = 1) : outer u f * outer u f = outer u f := by
  simpa only [h,mul_one,one_smul] using outer_sandwich u f 1

theorem flow_solution {x : ℝ → Vec d} (B : Mat d) (hd : ContDiff ℝ 1 x)
    (hx : ∀ t, HasDerivAt x (B.mulVec (x t)) t) (ht : 0 ≤ t) :
    (flow B t).mulVec (x 0) = x t := by
  have hs : StateOn (fun _ => B) x 0 t :=
    ⟨hd.contDiffOn.absolutelyContinuousOnInterval,.of_forall hx⟩
  have hh : MatrixOn (fun _ => B) (flow B) 0 t :=
    ⟨(flow_contDiff B).contDiffOn.absolutelyContinuousOnInterval,.of_forall (flow_deriv B)⟩
  exact (hh.state (x 0)).unique hs (const_coeff B) le_rfl ht (by simp)

theorem flow_back (h : gain f 1 u = 1) (b : ℝ) (ht : 0 ≤ t) :
    flow (back b u f) t = Real.exp (-b*t) • (1 : Mat d) + (1-Real.exp (-b*t)) • outer u f := by
  let R := outer u f
  apply Matrix.mulVec_injective
  funext x
  let v := R.mulVec x
  let y (r : ℝ) := Real.exp (-b*r) • (x-v) + v
  have hv : R.mulVec v = v := by
    rw [show v = _ from (rfl : v = R.mulVec x),Matrix.mulVec_mulVec,outer_idem h]
  have hd : ContDiff ℝ 1 y := by unfold y; fun_prop
  have he (r : ℝ) : HasDerivAt y ((back b u f).mulVec (y r)) r := by
    have h₁ : HasDerivAt (fun r => Real.exp (-b*r)) (Real.exp (-b*r)*(-b)) r := by
      simpa using ((hasDerivAt_id' r).const_mul (-b)).exp
    have h₂ := (h₁.smul_const (x-v)).add_const v
    have h₃ : R.mulVec (y r) = v := by
      unfold y
      rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_sub,hv,
        show R.mulVec x = v from rfl,sub_self,smul_zero,zero_add]
    rw [back,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,h₃]
    rw [show v - y r = -(Real.exp (-b*r) • (x-v)) from by unfold y; abel,
      smul_neg,smul_smul,← neg_smul,mul_comm b,← mul_neg]
    exact h₂
  have hh := flow_solution _ hd he ht
  rw [show y 0 = x by simp [y]] at hh
  rw [hh,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,sub_smul,one_smul]
  change y t = _ + (v - _ • v)
  unfold y
  rw [smul_sub]
  abel


theorem gain_back (h : gain f 1 u = 1) (b : ℝ) (ht : 0 ≤ t) (X Y : Mat d) :
    gain f (X * flow (back b u f) t * Y) u =
      Real.exp (-b*t) * gain f (X*Y) u +
      (1-Real.exp (-b*t)) * (gain f X u * gain f Y u) := by
  rw [flow_back h b ht]
  simp only [gain_dot,← Matrix.mulVec_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,outer_mul,Matrix.mulVec_add,Matrix.mulVec_smul,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

theorem zero_rank_square (h : gain f X u = 0) : (outer u f * X) ^ 2 = 0 := by
  rw [pow_two,← mul_assoc,outer_sandwich,h,zero_smul,zero_mul]

theorem rank_pow (u f : Vec d) (X : Mat d) (k : ℕ) :
    (outer u f * X)^(k+1) = gain f X u ^ k • (outer u f * X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,smul_mul_assoc,← mul_assoc,outer_sandwich,smul_mul_assoc,smul_smul,pow_succ]

variable {L D : Family m d} {w : Word d} {a : Control} {c : Timing}

theorem Allowed.append (ha : Allowed D a B) (C : Mat d) : Allowed (appendMode D C) a B := by
  cases a with
  | listed =>
    obtain ⟨i,hi⟩ := ha
    exact ⟨i.castSucc,by rwa [append_cast]⟩
  | hull =>
    obtain ⟨p,hp,rfl⟩ := ha
    let q : Vec (m+1) := Fin.lastCases 0 p
    refine ⟨q,⟨?_,?_⟩,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simp [q]
      | cast j => simpa [q] using hp.1 j
    · simp [Fin.sum_univ_castSucc,q,hp.2]
    · simp [mix,Fin.sum_univ_castSucc,q]

theorem Legal.append_mode (hw : Legal D a c w) (C : Mat d) : Legal (appendMode D C) a c w :=
  fun x hx => ⟨(hw x hx).1,(hw x hx).2.append C⟩

theorem Allowed.last (D : Family m d) (B : Mat d) (a : Control) :
    Allowed (appendMode D B) a B := by
  have h : Allowed (appendMode D B) .listed B := ⟨Fin.last m,(append_last _ _).symm⟩
  cases a
  · exact h
  · exact h.hull

theorem return_invariant (P : ℝ → Prop)
    (hP : ∀ x y z k : ℝ, P x → P y → P z → 0 ≤ k → k ≤ 1 → P (k*x+(1-k)*(y*z)))
    (h : gain f 1 u = 1) (hb : 0 < b)
    (hd : ∀ w, Legal D .listed c w → P (gain f (endpoint w) u))
    (hw : Legal (appendMode D (back b u f)) .listed c w) :
    P (gain f (endpoint w) u) := by
  suffices hs : ∀ v, Legal D .listed c v → P (gain f (endpoint w * endpoint v) u) by
    simpa using hs [] legal_nil
  induction w with
  | nil =>
    intro v hv
    simpa using hd v hv
  | cons a w ih =>
    obtain ⟨⟨ha,i,hi⟩,hw'⟩ := legal_cons.mp hw
    intro v hv
    rw [endpoint_cons,hi]
    cases i using Fin.lastCases with
    | last =>
      rw [append_last,gain_back h b ha.1.le]
      refine hP _ _ _ _ (ih hw' v hv) (by simpa using ih hw' [] legal_nil)
        (hd v hv) (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) ha.1.le
    | cast j =>
      rw [append_cast,mul_assoc]
      have hv' := legal_append.mpr ⟨hv,legal_cons.mpr ⟨⟨ha,j,(hi.trans (append_cast _ _ _))⟩,legal_nil⟩⟩
      simpa only [endpoint_append,endpoint_cons,endpoint_nil,one_mul,hi,append_cast]
        using ih hw' (v ++ [a]) hv'

theorem return_bound (h : gain f 1 u = 1) (hb : 0 < b)
    (hd : ∀ w, Legal D .listed c w → 1 ≤ gain f (endpoint w) u)
    (hw : Legal (appendMode D (back b u f)) .listed c w) :
    1 ≤ gain f (endpoint w) u := by
  refine return_invariant (fun x => 1 ≤ x) ?_ h hb hd hw
  intro x y z k hx hy hz hk hk'
  linarith only [mul_le_mul_of_nonneg_left hx hk,
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hy hz) (sub_nonneg.mpr hk')]

variable [NeZero d]

theorem return_all (h : gain f 1 u = 1) (hb : 0 < b)
    (hd : ∀ w, Legal D .listed .free w → 1 ≤ gain f (endpoint w) u)
    (hx : FiniteEndpoint (appendMode D (back b u f)) a c X) :
    1 ≤ gain f X u := by
  obtain ⟨t,_,he⟩ := hx.free (Nat.succ_pos _) .listed
  refine closure_minimal ?_ (isClosed_le continuous_const (continuous_gain f u)) he
  rintro _ ⟨w,hw,_,rfl⟩
  exact return_bound h hb hd hw

theorem gain_obstructs (hm : 0 < m) (hc : ValidClock c)
    (hd : ∀ w, Legal L a c w → 1 ≤ gain f (endpoint w) u) : ¬ Stable L a c := by
  rintro ⟨A,ha,hs⟩
  have hf := ha.fundamental
  have ht : Tendsto (fun t => gain f (evolution A 0 t) u) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_gain f u).tendsto 0).comp (hs.attractive.tendsto_zero hf)
  obtain ⟨t,⟨_,hx⟩,hl⟩ := ((hf.word_times hm ha hc).and_eventually
    (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  refine (not_le.mpr hl) (closure_minimal ?_ (isClosed_le continuous_const (continuous_gain f u)) hx)
  rintro _ ⟨w,hw,_,rfl⟩
  exact hd w hw

theorem return_obstructs (h : gain f 1 u = 1) (hb : 0 < b)
    (hd : ∀ w, Legal D .listed .free w → 1 ≤ gain f (endpoint w) u) :
    ¬ Stable (appendMode D (back b u f)) .hull .free :=
  gain_obstructs (u := u) (f := f) (Nat.succ_pos _) trivial
    (fun w hw => return_all h hb hd (Or.inl ⟨w,hw,rfl⟩))

end OpenLoop
end
