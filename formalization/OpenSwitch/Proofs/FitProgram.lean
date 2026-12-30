module

public import OpenSwitch.Proofs.RequestAccess

/-!
Compute the offsets, corrected maps and rational scale for a recorded preset and requested
bound.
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

namespace Recorded

variable {ι α : Type} [Primcodable α] {c : ι → α} {q : ι → Request}
  {i j : ∀ t, Fin (q t).n} {s : ∀ t, Fin (q t).h} {ε : ι → ℚ}

open Primrec
theorem matSum_pr : Primrec (List.sum : List (RatMat d) → RatMat d) :=
  (list_foldr (h := fun (_ : List (RatMat d)) v => v.1 + v.2)
    Primrec.id (const (0 : RatMat d)) (Primrec₂.mk (Calc.mat fun i j =>
      rat_add.comp (Calc.atM (fst.comp snd) i j) (Calc.atM (snd.comp snd) i j)))).of_eq
    fun l => by induction l <;> simp_all

theorem delta_read (h : Recorded c q) (hi : Coded c (fun t => (i t).val)) :
    Coded c (fun t => delta (q t).data (i t)) := (h.support hi).pr₂ (h.column hi) out_pr

theorem total_read (h : Recorded c q) (hi : Coded c (fun t => (i t).val)) :
    Coded c (fun t => accum (q t).data (i t)) := by
  let d := fun t => (q t).n
  let term := fun t (j : Fin (d t)) => if j.val ≤ (i t).val then delta (q t).data j else 0
  suffices hh : Coded c (fun t => List.ofFn (term t)) from
    (hh.pr matSum_pr).eq fun _ => List.sum_ofFn
  refine Coded.over_range (x := term) h.width ?_
  have hj := (Coded.self (stepped c d)).snd
  have hh := (hj.pair (listed hi)).pr (nat_le.comp fst snd).decide
  exact (hh.cond ((h.lift d).delta_read (i := Sigma.snd) hj) (Coded.const 0)).eq
    fun z => by simp [term,stepped]

theorem offsets (h : Recorded c q) (hi : Coded c (fun t => (i t).val)) (he : Coded c ε) :
    Coded c (fun t => (layout (q t).data (ε t)).offset (i t)) := by
  have ht := (h.delta_read (h.vert h.root)).pr₂ (h.total_read hi) msub_pr
  exact he.pr₂ ht (Primrec₂.mk (Calc.scale fst snd))

theorem inj (h : Recorded c q) (hi : Coded c (fun t => (i t).val)) (he : Coded c ε) :
    Coded c (fun t => (circuit (q t).data (ε t)).U (i t)) :=
  ((h.point hi).pair ((h.getFrame hi).pair (h.offsets hi he))).pr store_pr

theorem ret (h : Recorded c q) (hs : Coded c (fun t => (s t).val)) (he : Coded c ε) :
    Coded c (fun t => (circuit (q t).data (ε t)).V (s t)) := by
  have hi := h.vert hs
  have hf := (h.getFrame hi).pr (Calc.inverse Primrec.id)
  exact ((h.point hi).pair (hf.pair ((h.offsets hi he).pair (h.correction hs he)))).pr read_pr

theorem transfer (h : Recorded c q) (hs : Coded c (fun t => (s t).val))
    (hj : Coded c (fun t => (j t).val)) (e : ℚ) :
    Coded c (fun t => crossRead (q t).data (s t) (j t) e) :=
  (h.ret hs (Coded.const e)).pr₂ (h.inj hj (Coded.const e)) (Primrec₂.mk (Calc.mm fst snd))

theorem fee_record (h : Recorded c q) (hs : Coded c (fun t => (s t).val))
    (hj : Coded c (fun t => (j t).val)) (he : Coded c ε) :
    Coded c (fun t => jumpCost (q t).data (s t) (j t) (ε t)) :=
  ((h.transfer hs hj 1).pair ((h.transfer hs hj (-1)).pair ((h.pole_read hs hj).pair he))).pr cost_pr

theorem small (h : Recorded c q) : Coded c (fun t => tiny (q t).data) := by
  let d := fun t => (q t).h
  have hb := (h.lift d).boost (s := Sigma.snd) (Coded.self (stepped c d)).snd
  have ht := hb.pr (rat_mul.comp (const 2) (rat_abs.comp (Calc.atM Primrec.id 0 0)))
  have hh := Coded.finite_sum (x := fun t s => 2*|slotBoost (q t).data s 0 0|) h.count ht
  exact ((Coded.const (1:ℚ)).pr₂ hh rat_add).pr rat_inv

theorem price_read (h : Recorded c q) : Coded c (fun t => price (q t).data (q t).L) := by
  have hn := (Coded.const 2).pr₂ h.width nat_mul
  have hk := h.small.pr₂ hn (Primrec₂.mk (Search.rat_pow_pr fst snd))
  have ht := h.exp.pr (rat_div.comp (const (1:ℚ)) (rat_mul.comp (const 2) Primrec.id))
  have ht' := (hk.pr (Calc.qsq Primrec.id)).pr₂ ht rat_mul
  exact ((h.limit.pr rat_abs).pr₂ (hk.pr rat_inv) rat_add).pr₂
    ((Coded.const (4:ℚ)).pr₂ ht' rat_div) rat_add

theorem vertex_budget (h : Recorded c q) (hs : Coded c (fun t => (s t).val)) (he : Coded c ε) :
    Coded c (fun t => ∑ j, jumpCost (q t).data (s t) j (ε t)) := by
  let d := fun t => (q t).n
  have hx := (h.lift d).fee_record (s := fun z => s z.1) (j := fun z => z.2)
    (listed (d := d) hs) (Coded.self (stepped c d)).snd (listed (d := d) he)
  exact Coded.finite_sum (x := fun t j => jumpCost (q t).data (s t) j (ε t)) h.width hx

theorem epsilon (h : Recorded c q) : Coded c (fun t => fitted (q t).data (q t).L) := by
  let d := fun t => (q t).h
  have h₁ := (h.lift d).vertex_budget (s := Sigma.snd) (Coded.self (stepped c d)).snd
    (listed (d := d) h.price_read)
  have hh := Coded.finite_sum (x := fun t s =>
    ∑ j, jumpCost (q t).data s j (price (q t).data (q t).L)) h.count h₁
  exact ((Coded.const (1:ℚ)).pr₂ hh rat_add).pr rat_inv

theorem output (h : Recorded c q) (he : Coded c ε) :
    Coded c (fun t => circuitCode (circuit (q t).data (ε t))) := by
  have hn := (h.width.pr natCode_pr).append (h.count.pr natCode_pr)
  have hm := ((hn.append (h.root.pr natCode_pr)).append (h.prior.pr natCode_pr)).append
    (h.gain.pr natCode_pr)
  let H := fun t => (q t).h
  let N := fun t => (q t).n
  have hs := (Coded.self (stepped c H)).snd
  have hj := (Coded.self (stepped c N)).snd
  have hv' := ((h.lift H).vert (s := fun z => z.2) hs).pr natCode_pr
  have hu' := ((h.lift N).inj (i := fun z => z.2) hj (listed (d := N) he)).pr Calc.rect_out
  have hw' := ((h.lift H).ret (s := fun z => z.2) hs (listed (d := H) he)).pr Calc.rect_out
  have hv := Coded.over_range (x := fun t s => natCode ((q t).data.vertex s).val) h.count
    hv'
  have hu := Coded.over_range (x := fun t i => rectCode ((circuit (q t).data (ε t)).U i)) h.width
    hu'
  have hw := Coded.over_range (x := fun t s => rectCode ((circuit (q t).data (ε t)).V s)) h.count
    hw'
  exact ((hm.append (hv.pr list_flatten)).append (hu.pr list_flatten)).append (hw.pr list_flatten)

end Recorded

end PolyCircuit
end OpenLoop
end
