module

public import OpenSwitch.Proofs.SignReversal
public import OpenSwitch.Proofs.ReturnLie

/-!
Combine the sign bounds with generation of both pairs of row and column orbits.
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

namespace SignData

variable {R H L δ : ℚ} {e N : ℕ}
    (g : SignData D R A P N H L δ e)
include g

theorem span_zero :
    let C := signBuild P L
    OrbitsSpan C (rootColumn C) (signs C δ false) := by
  rw [span_iff,sign_zero_eq]
  have hp := fitted_pos P L
  have hl := g.letters
  exact ⟨ambient_col g.fixed hp hl g.poly,ambient_row g.fixed g.repeated hp hl g.poly
    (sign_separates hl.1 hl.2.1 g.pos le_rfl)⟩

theorem span_one_sign :
    let C := signBuild P L
    OrbitsSpan C (priorColumn C) (signs C δ true) := by
  rw [span_iff,sign_one_eq,as_smul]
  have hp := fitted_pos P L
  have hl := g.letters
  refine ⟨prior_cyclic g.fixed hp hl g.poly,fun S hs hf => ?_⟩
  have hw := weight_pos g.pos
  exact ambient_row g.fixed g.repeated hp hl g.poly
    (sign_separates hl.1 hl.2.1 g.pos hw.le) S hs
    ((S.smul_mem_iff (Rat.cast_ne_zero.mpr (inv_ne_zero hw.ne'))).mp hf)

theorem test : SignTest (signBuild P L) δ e :=
  have ht := sign_initial g.poly.2.1 g.pos
  ⟨ht.1,sign_prior g.poly g.pos,ht.2,fun hh w => ⟨g.reject_root hh w,g.reject_pre hh w⟩,
    successful g.poly g.pos g.letters g.separates,g.power,g.span_zero,g.span_one_sign⟩

end SignData

end PolyCircuit
end OpenLoop
end
