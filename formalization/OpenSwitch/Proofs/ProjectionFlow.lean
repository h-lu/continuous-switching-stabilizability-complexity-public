module

public import OpenSwitch.Proofs.ReturnSuccess
public import OpenSwitch.Proofs.ReverseMean

/-!
Compute the exponential of a damped projection and recover discrete words by taking long holds.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Hold

variable {P : Mat d} {L : Family m d} {u f : Vec d} {t r : ℝ}
  {w : Word d} {c : Timing}

theorem flow_idem (h : P * P = P) (ht : 0 ≤ t) :
    flow (P-1) t = Real.exp (-t) • (1 : Mat d) + (1-Real.exp (-t)) • P := by
  apply Matrix.mulVec_injective
  funext x
  let v := P.mulVec x
  let y (s : ℝ) := Real.exp (-s) • (x-v) + v
  have hv : P.mulVec v = v := by unfold v; rw [Matrix.mulVec_mulVec,h]
  have hd : ContDiff ℝ 1 y := by unfold y; fun_prop
  have he (s : ℝ) : HasDerivAt y ((P-1).mulVec (y s)) s := by
    have h₁ : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id' s).neg.exp
    have h₂ := (h₁.smul_const (x-v)).add_const v
    have h₃ : P.mulVec (y s) = v := by
      unfold y
      rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_sub,hv,
        show P.mulVec x = v from rfl,sub_self,smul_zero,zero_add]
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,h₃,show v - y s = (-Real.exp (-s)) • (x-v) by
      unfold y; rw [neg_smul]; abel]
    exact h₂
  have hh := flow_solution _ hd he ht
  rw [show y 0=x by simp [y]] at hh
  rw [hh,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,sub_smul,one_smul]
  change y t = _ + (v - _ • v)
  unfold y
  rw [smul_sub]
  abel

theorem idem_tendsto (h : P*P=P) : Tendsto (flow (P-1)) atTop (𝓝 P) := by
  have hh := Real.tendsto_exp_neg_atTop_nhds_zero
  have ht := (hh.smul_const (1:Mat d)).add ((tendsto_const_nhds (x := (1:ℝ)) |>.sub hh).smul_const P)
  simp only [zero_smul,sub_zero,one_smul,zero_add] at ht
  exact ht.congr' ((eventually_ge_atTop 0).mono fun _ he => (flow_idem h he).symm)

def damp (L : Family m d) : Family m d := fun i => L i-1
def repeatHolds (L : Family m d) (l : List (Fin m)) (t : ℝ) : Word d :=
  l.map fun i => (t,damp L i)

theorem repeat_legal (L : Family m d) (l : List (Fin m)) (ht : Duration c t) :
    Legal (damp L) .listed c (repeatHolds L l t) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨ht,i,rfl⟩

variable {Q : Table m d}

theorem real_idem {P : RatMat d} (h : P*P=P) : realMat P * realMat P = realMat P := by
  rw [← realMat_mul,h]

theorem repeated_limit (h : ∀ i, Q i * Q i = Q i) (l : List (Fin m)) :
    Tendsto (fun t => endpoint (repeatHolds (realize Q) l t)) atTop
      (𝓝 (realMat (discrete Q l))) := by
  induction l with
  | nil => simp [repeatHolds]
  | cons i l ih =>
    simp only [repeatHolds,List.map_cons,endpoint_cons,PolyCircuit.disc_cons,realMat_mul] at *
    exact ih.mul (idem_tendsto (real_idem (h i)))

theorem gain_affine (f u : Vec d) (k : ℝ) (A B : Mat d) :
    gain f (k • A + (1-k) • B) u = k*gain f A u + (1-k)*gain f B u := by
  simp only [gain_dot,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem gain_lower (hp : ∀ i, Q i * Q i = Q i) {v g : QVec d} {b : ℚ}
    (hg : ∀ l, b ≤ PolyCircuit.evalQ Q v g l)
    (hw : Legal (damp (realize Q)) .listed c w) :
    (b:ℝ) ≤ gain (asReal g) (endpoint w) (asReal v) := by
  suffices hh : ∀ l : List (Fin m), (b:ℝ) ≤
      gain (asReal g) (endpoint w * realMat (discrete Q l)) (asReal v) by
    simpa using hh []
  induction w with
  | nil =>
    intro l
    rw [endpoint_nil,one_mul,← PolyCircuit.cast_eval]; exact_mod_cast hg l
  | cons a w ih =>
    intro l
    obtain ⟨⟨hd,i,he⟩,ht⟩ := legal_cons.mp hw
    have h₁ := ih ht l
    have h₂ := ih ht (l++[i])
    rw [PolyCircuit.disc_append,PolyCircuit.disc_cons,PolyCircuit.disc_nil,one_mul,realMat_mul,
      ← mul_assoc] at h₂
    have hk := (Real.exp_pos (-a.1)).le
    have hk' : 0 ≤ 1-Real.exp (-a.1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hd.1]))
    rw [endpoint_cons,he,damp,realize,flow_idem (real_idem (hp i)) hd.1.le,
      mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,add_mul,Matrix.smul_mul,Matrix.smul_mul,gain_affine]
    linarith only [mul_le_mul_of_nonneg_left h₁ hk,mul_le_mul_of_nonneg_left h₂ hk']

end Hold

end OpenLoop
end
