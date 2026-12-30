module

public import OpenSwitch.Proofs.LieClosure

/-!
Recover the scalar direction from the trace and exclude proper invariant subspaces.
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

variable {L : Family m d} {S : Submodule ℝ (Mat d)} {u f : Vec d}

def centered (d : ℕ) : Mat d →ₗ[ℝ] Mat d where
  toFun := traceless
  map_add' A B := by rw [traceless,traceless,traceless,Matrix.trace_add,add_div,add_smul]; abel
  map_smul' c A := by
    simp only [traceless,Matrix.trace_smul,smul_eq_mul,smul_sub,smul_smul,mul_div_assoc,RingHom.id_apply]

theorem center_comm (A B : Mat d) :
    traceless A * traceless B - traceless B * traceless A = traceless (A*B - B*A) := by
  simp only [traceless,Matrix.trace_sub,Matrix.trace_mul_comm A B,sub_self,zero_div,zero_smul,
    sub_zero,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,smul_smul]
  rw [mul_comm (B.trace / _) (A.trace / _)]
  abel

theorem traceless_trace [NeZero d] (A : Mat d) : (traceless A).trace=0 := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp [traceless,div_mul_cancel₀ _ hd]

theorem UnitalLie.full [NeZero d] (hl : UnitalLie L) : FullLie L := by
  intro X
  constructor
  · intro h
    let T := LinearMap.ker (Matrix.traceLinearMap (Fin d) ℝ ℝ)
    apply show X ∈ T → _ from fun hx => hx
    apply h T (fun i => traceless_trace _)
    intro A _ B _
    change (A*B-B*A).trace=0
    rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]
  intro hx S hs hc
  let T := S.comap (centered d)
  have hOne : (1:Mat d) ∈ T := by
    change traceless (1:Mat d) ∈ S
    simp [traceless]
  have ht : T = ⊤ := by
    refine hl _ hOne hs ?_
    intro A ha B hb
    change traceless (A*B-B*A) ∈ S
    rw [← center_comm]
    exact hc _ ha _ hb
  have hh : traceless X ∈ S := show X ∈ T from ht.symm ▸ Submodule.mem_top
  simpa [traceless,hx] using hh

def invariants (V : Submodule ℝ (Vec d)) : Submodule ℝ (Mat d) where
  carrier := {A | ∀ x ∈ V, A.mulVec x ∈ V}
  zero_mem' := by simp
  add_mem' := by
    intro A B ha hb x hx
    rw [Matrix.add_mulVec]
    exact V.add_mem (ha _ hx) (hb _ hx)
  smul_mem' := by
    intro c A ha x hx
    rw [Matrix.smul_mulVec]; exact V.smul_mem _ (ha _ hx)

theorem UnitalLie.irred (hl : UnitalLie L) : Irreducible L := by
  intro V hv
  have ht : invariants V = ⊤ := by
    refine hl _ (fun x hx => by simpa) hv ?_
    intro A ha B hb x hx
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact V.sub_mem (ha _ (hb _ hx)) (hb _ (ha _ hx))
  by_cases h : ∀ x ∈ V, x = 0
  · exact .inl ((Submodule.eq_bot_iff _).mpr h)
  push Not at h
  obtain ⟨x,hx,hne⟩ := h
  obtain ⟨y,hy⟩ := not_forall.mp (mt dot_null hne)
  right
  apply Submodule.eq_top_iff'.mpr
  intro z
  have hz : outer z y ∈ invariants V := ht.symm ▸ Submodule.mem_top
  have hh := hz x hx
  rw [outer_mul] at hh
  exact (V.smul_mem_iff hy).mp hh

theorem UnitalLie.both [NeZero d] (hl : UnitalLie L) : FullLie L ∧ Irreducible L :=
  ⟨hl.full,hl.irred⟩

end PolyCircuit
end OpenLoop
end
