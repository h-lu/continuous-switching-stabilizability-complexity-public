module

public import OpenSwitch.Proofs.RatioSigns
public import OpenSwitch.Proofs.ConeDecision

/-!
Obtain a finite zero and a uniform exponent gap, and transfer halting to the two promised
sides.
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

variable {δ R H L : ℚ} {e B : ℕ}

theorem SignData.ratio (g : SignData D R A P B H L δ e) (hh : Halt e) :
    let C := signBuild P L
    RatioWords (projections C) (priorColumn C) (rootColumn C) (signs C δ true) := by
  intro C r _
  obtain ⟨p,hp⟩ := start_strict g.letters g.pos g.separates hh
  have hs := east_strict g.letters g.pos g.half p
  obtain ⟨w,hw,hx⟩ := omitted_lap g.fixed (fitted_pos _ _) g.poly
  have hg : 0 < P.G := Nat.zero_lt_of_lt g.fixed.1
  obtain ⟨k,hk,hk'⟩ := focus_ratio (a := (P.G:ℚ)^4) g.letters.1 g.letters.2.1
    (by positivity) hx hs hp r
  obtain ⟨z,a,ha,he⟩ := focus_eval g.letters g.poly g.pos p k w
  have hy := he (rootColumn C)
  rw [hw] at hy
  refine ⟨z,hy.trans_lt (mul_neg_of_pos_of_neg ha hk),?_⟩
  rw [hy,he,Rat.cast_mul,Rat.cast_mul,← mul_neg,mul_left_comm]
  exact mul_lt_mul_of_pos_left hk' (Rat.cast_pos.mpr ha)

namespace SignFamily
variable (F : SignFamily)

theorem ratio {e} (hh : Halt e) : RatioWords (F.P e) (F.a e) (F.z e) (F.f e) := by
  intro r hr
  obtain ⟨w,hw⟩ := (F.data e).ratio hh r hr
  exact ⟨w.map (F.embed e),by simp only [evalQ,up]; exact hw⟩

theorem gap_correct (e) (u c) (hc : GapClass u c) :
    let L := realize (beforeGap (F.P e) (F.a e) (F.f e))
    (Halt e → FiniteZero (F.P e) (F.a e) (F.f e) u c ∧ optimal L u c ≤ -2) ∧
    (¬ Halt e → optimal L u c = 0) := by
  have h := (F.test e).2.1
  constructor
  · intro hh
    have hz := root_zero (F.idem e) (F.root_map e) (F.ratio hh) h u hc
    exact ⟨hz,gap_zero_bound h hc.1 hz⟩
  · exact fun hh => gap_reject F.pos (F.proj e) h (fun l => (F.reject hh l).2) u hc.1

def gap (e : ℕ) := shifted (-1) (beforeGap (F.P e) (F.a e) (F.f e))

theorem gap_effective : EffectiveTable F.gap := by
  have ht : EffectiveTable (fun e i => F.P e i-1) := effective_of_entries fun i j k =>
    Primrec.rat_sub.to_comp.comp (F.table.entry i j k) (Computable.const _)
  have hh : EffectiveTable (fun e => beforeGap (F.P e) (F.a e) (F.f e)) := by
    apply effective_append ht
    intro i j
    exact Primrec.rat_mul.to_comp.comp (Computable.const _)
      (Primrec.rat_sub.to_comp.comp (Primrec.rat_mul.to_comp.comp
        ((Calc.atFn Primrec.id i).to_comp.comp F.a_comp)
        ((Calc.atFn Primrec.id j).to_comp.comp F.f_comp)) (Computable.const _))
  exact (shiftProgram_pr.to_comp.comp ((Computable.const (ratCode (-1))).pair hh)).of_eq
    fun e => shift_program _ _

theorem gap_reduction : GapReduction F.gap := by
  refine ⟨F.gap_effective,fun e => ?_⟩
  obtain ⟨hu,hv⟩ := F.cyclic e (F.test e).2.2.2.2.2.2.2
  obtain ⟨hi,hl,hr⟩ := gap_structure (F.idem e) (F.test e).2.1 hu hv
  refine ⟨hi,hl,hr,fun u c hc => ?_⟩
  rw [gap,gap_shift _ _ _ _ hc.1]
  have ht := F.gap_correct e u c hc
  exact ⟨fun hh => by linarith only [(ht.1 hh).2],fun hh => by rw [ht.2 hh,zero_add]⟩

end SignFamily

theorem gap_undecidable {T : ℕ → Table m 5} (h : GapReduction T)
    (u c) (hc : GapClass u c) :
    ¬ PromiseTest (gapSide m u c (fun r => r ≤ -1)) (gapSide m u c (fun r => r = 1)) := by
  apply no_promise halt_complete.2.1 (f := fun e => encode (T e)) h.1
  · exact fun e he => ⟨T e,rfl,(h.2 e).1,((h.2 e).2.2.2 u c hc).1 he⟩
  · exact fun e he => ⟨T e,rfl,(h.2 e).1,((h.2 e).2.2.2 u c hc).2 he⟩

end PolyCircuit
end OpenLoop
end
