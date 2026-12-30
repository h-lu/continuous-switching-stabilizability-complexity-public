module

public import OpenSwitch.Proofs.IntegralBasis
public import OpenSwitch.Proofs.ReturnLie

/-!
Transport cyclic rows and columns through the extra coordinate and the physical change of
basis.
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

open Lift

variable {L : Family m d} {u f : Vec d} {a : ℕ} {b : ℝ}

theorem tails_closed {V : Submodule ℝ (Vec (d+1))} (hv : ColStable (extModes L a) V) :
    ColStable L (V.comap (inclusion d).toLinearMap) := by
  intro i x hx
  have hh := hv i _ (show inclusion d x ∈ V from hx)
  rw [extModes,aux_incl,map_sub,map_smul] at hh
  exact (V.sub_mem_iff_left (V.smul_mem (a:ℝ) (show inclusion d x ∈ V from hx))).mp hh

theorem ext_cyclic (hm : 0 < m) (hp : ∀ i, L i * L i = L i)
    (ha : 1 < a) (hb : b ≠ 0) (hu : CyclicCol L u) :
    CyclicCol (extModes L a) (Fin.cons 1 (b • u)) := by
  intro V hv hx
  let W := V.comap (inclusion d).toLinearMap
  have hw := tails_closed hv
  let i : Fin m := ⟨0,hm⟩
  have hh := hv i _ hx
  rw [extModes,aux_act,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at hh
  have hy : (L i).mulVec (b • u) - (a:ℝ) • (b • u) ∈ W := hh
  have hz := hw i _ hy
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hp,Matrix.mulVec_smul _ (a:ℝ)] at hz
  have ha' : 1 < (a:ℝ) := by exact_mod_cast ha
  have hp' : (L i).mulVec (b • u) ∈ W := by
    apply (W.smul_mem_iff (sub_ne_zero.mpr ha'.ne)).mp
    rw [sub_smul,one_smul]
    exact hz
  have ht := (W.smul_mem_iff (zero_lt_one.trans ha').ne').mp ((W.sub_mem_iff_right hp').mp hy)
  have hw' : W = ⊤ := hu _ hw ((W.smul_mem_iff hb).mp ht)
  have h₁ : unit (n := d+1) 0 ∈ V := by
    rw [cons_incl,one_smul] at hx
    exact (V.add_mem_iff_right (show inclusion d (b • u) ∈ V from ht)).mp hx
  apply Submodule.eq_top_iff'.mpr
  intro x
  rw [← Fin.cons_self_tail x,cons_incl]
  exact V.add_mem (show Fin.tail x ∈ W by rw [hw']; exact Submodule.mem_top)
    (V.smul_mem _ h₁)

theorem aux_transpose (r : ℝ) (P : Mat d) :
    auxiliary r P.transpose = (auxiliary r P).transpose := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply,eq_comm]

theorem ext_cyclic_row (hm : 0 < m) (hp : ∀ i, L i * L i = L i)
    (ha : 1 < a) (hb : b ≠ 0) (hf : CyclicRow L f) :
    CyclicRow (extModes L a) (Fin.cons 1 (b • f)) := by
  let M : Family m d := fun i => (L i).transpose
  have he : CyclicCol M f := by
    intro V hv
    apply hf V
    simpa only [M,ColStable,RowStable,Matrix.mulVec_transpose] using hv
  have hi (i) : M i * M i = M i := by simp only [M,← Matrix.transpose_mul,hp]
  intro V hv
  apply ext_cyclic hm hi ha hb he
  simpa only [M,ColStable,RowStable,extModes,aux_transpose,Matrix.mulVec_transpose] using hv

theorem UnitalLie.change {S T : Mat d} {B : Family m d} (h : UnitalLie L)
    (hp : InversePair S T) (he : ∀ i, B i = S * L i * T) : UnitalLie B := by
  intro V h₁ hv hc
  let F : Mat d →ₗ[ℝ] Mat d :=
    { toFun := fun X => S*X*T
      map_add' := fun X Y => by rw [mul_add,add_mul]
      map_smul' := fun c X => by rw [mul_smul_comm,smul_mul_assoc,RingHom.id_apply] }
  have hw : V.comap F = ⊤ := by
    apply h
    · change S*1*T ∈ V
      rw [mul_one,hp.st]
      exact h₁
    · intro i
      change S*L i*T ∈ V
      rw [← he]
      exact hv i
    · intro X hx Y hy
      have hh := hc (S*X*T) hx (S*Y*T) hy
      rw [hp.mul,hp.mul,← sub_mul,← mul_sub] at hh
      exact hh
  apply Submodule.eq_top_iff'.mpr
  intro X
  have hy : T*X*S ∈ V.comap F := by rw [hw]; exact Submodule.mem_top
  change S*(T*X*S)*T ∈ V at hy
  rwa [hp.symm.undo] at hy

theorem lift_lie {P : Table m d} {v g : QVec d} {η : ℚ}
    (hm : 0 < m) (hp : ∀ i, realize P i * realize P i = realize P i)
    (ha : 1 < a) (hb : 0 < η) (hg : pairQ g v = 0)
    (hu : CyclicCol (realize P) (asReal v)) (hf : CyclicRow (realize P) (asReal g)) :
    let B := realize (liftTable P a η v g)
    FullLie B ∧ Irreducible B := by
  apply UnitalLie.both
  apply UnitalLie.change _ (pair d) (lift_eq P a η v g)
  intro V h₁ hv hc
  have he := normalized hg η
  rw [gain_one] at he
  have hη := Rat.cast_ne_zero (α := ℝ) |>.mpr hb.ne'
  apply cyclic_full (L := extModes (realize P) a) hc he
  · have hh := hv (Fin.last m)
    rw [append_last,back,one_smul] at hh
    exact (V.sub_mem_iff_left h₁).mp hh
  · intro i
    simpa using hv i.castSucc
  · rw [real_lift]; exact ext_cyclic hm hp ha hη hu
  · rw [real_lift]; exact ext_cyclic_row hm hp ha hη hf

end PolyCircuit
end OpenLoop
end
