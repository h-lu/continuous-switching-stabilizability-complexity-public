module

public import OpenSwitch.Proofs.Fibers

/-!
A resultant detects differences of roots, and its polynomial in the displacement is nonzero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Decision
open Timed


open Polynomial
variable {a : ℕ} {f : ℝ → ℝ} {p : Uni}
theorem distance_resultant (hp : p.natDegree ≤ a) (he : ∀ x, p.eval x = f x) (t : ℝ) :
    distanceTest a f t = resultant p (taylor t p) a a :=
  eliminant_eq hp (by simpa only [natDegree_taylor]) he
    (fun x => by simp [taylor_apply,he])

theorem distance_zero (h : Line a f) (ha : 0 < a) {x y : ℝ}
    (hx : f x = 0) (hy : f y = 0) : distanceTest a f (y-x) = 0 := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨u,v,_,_,hs⟩ := exists_mul_add_mul_eq_C_resultant p (taylor (y-x) p) hp
    (by rw [natDegree_taylor]; exact hp : (taylor (y-x) p).natDegree ≤ a) (.inl ha.ne')
  rw [distance_resultant hp he]
  have hh := congrArg (eval x) hs
  simp [taylor_apply,he,hx,hy] at hh
  exact hh.symm

theorem distance_some (hp : p ≠ 0) (he : ∀ x, p.eval x = f x) :
    ∃ t, distanceTest p.natDegree f t ≠ 0 := by
  let q := liftPoly p
  have hq : q ≠ 0 := Polynomial.map_ne_zero hp
  have hd : q.natDegree = p.natDegree := natDegree_map _
  let S := (q.roots.toFinset : Set ℂ)
  have hs : S.Finite := Finset.finite_toSet _
  obtain ⟨t,ht⟩ := ((hs.prod hs).image (fun z => (z.2-z.1).re)).exists_notMem
  refine ⟨t,?_⟩
  let g := liftPoly (taylor t p)
  have hg : g.natDegree ≤ p.natDegree := by
    rw [show g.natDegree = (taylor t p).natDegree from natDegree_map _,natDegree_taylor]
  have hr : resultant q g p.natDegree p.natDegree ≠ 0 := by
    have hu := resultant_eq_prod_eval q g _ hg (IsAlgClosed.splits _)
    rw [hd] at hu
    rw [hu]
    apply mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq))
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp h
    change eval z (liftPoly (taylor t p)) = 0 at he
    rw [taylor_apply,liftPoly,Polynomial.map_comp,Polynomial.map_add,map_X,map_C,
      eval_comp,eval_add,eval_X,eval_C] at he
    have hh : z + (t:ℂ) ∈ q.roots := (mem_roots hq).mpr he
    apply ht
    refine ⟨(z,z+t),⟨Multiset.mem_toFinset.mpr hz,Multiset.mem_toFinset.mpr hh⟩,?_⟩
    simp
  rw [distance_resultant le_rfl he]
  intro h
  apply hr
  unfold q g liftPoly
  rw [resultant_map_map,h,map_zero]

end Decision
end OpenLoop
end
