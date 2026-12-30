module

public import OpenSwitch.Proofs.FrameCompute

/-!
Recover the geometric and algebraic data of an individual slot from a recorded fitting request.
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

def Recorded {ι α : Type} [Primcodable α] (c : ι → α) (q : ι → Request) :=
  Coded c (fun t => (q t).fields)

def stepped {ι α : Type} (c : ι → α) (d : ι → ℕ) (z : Σ t, Fin (d t)) := (c z.1,z.2.val)

theorem listed {ι α β : Type} [Primcodable α] [Primcodable β]
    {c : ι → α} {d : ι → ℕ} {f : ι → β} (h : Coded c f) :
    Coded (stepped c d) (fun z => f z.1) :=
  h.along Sigma.fst (Coded.self (stepped c d)).fst

namespace Recorded

variable {ι α : Type} [Primcodable α] {c : ι → α} {q : ι → Request}
  {i j : ∀ t, Fin (q t).n} {s : ∀ t, Fin (q t).h} {ε : ι → ℚ}

theorem get (h : Recorded c q) : Coded c (fun t => (q t).fields) := h

theorem lift (h : Recorded c q) (d : ι → ℕ) :
    Recorded (stepped c d) (fun z => q z.1) := listed h.get

theorem width (h : Recorded c q) : Coded c (fun t => (q t).n) := h.get.fst
theorem count (h : Recorded c q) : Coded c (fun t => (q t).h) := h.get.snd.fst
theorem gain (h : Recorded c q) : Coded c (fun t => (q t).data.G) := h.get.snd.snd.fst
theorem exp (h : Recorded c q) : Coded c (fun t => (q t).data.E) := h.get.snd.snd.snd.fst
theorem root (h : Recorded c q) : Coded c (fun t => (q t).data.root.val) :=
  h.get.snd.snd.snd.snd.fst
theorem prior (h : Recorded c q) : Coded c (fun t => (q t).data.pre.val) :=
  h.get.snd.snd.snd.snd.snd.fst
theorem limit (h : Recorded c q) : Coded c (fun t => (q t).L) :=
  h.get.snd.snd.snd.snd.snd.snd.fst

theorem node (h : Recorded c q) (hi : Coded c (fun t => (i t).val)) :
    Coded c (fun t => vertexData (q t).data (i t)) :=
  Coded.ofFn_at (n := fun t => (q t).n) (x := fun t => vertexData (q t).data)
    h.get.snd.snd.snd.snd.snd.snd.snd.fst i hi

theorem edge (h : Recorded c q) (hi : Coded c (fun t => (i t).val)) :
    Coded c (fun t => rawEdge ((q t).data.edge (i t))) := (h.node hi).fst

theorem slot (h : Recorded c q) (hs : Coded c (fun t => (s t).val)) :
    Coded c (fun t => slotData (q t).data (s t)) :=
  Coded.ofFn_at (n := fun t => (q t).h) (x := fun t => slotData (q t).data)
    h.get.snd.snd.snd.snd.snd.snd.snd.snd s hs

theorem vert (h : Recorded c q) (hs : Coded c (fun t => (s t).val)) :
    Coded c (fun t => ((q t).data.vertex (s t)).val) := (h.slot hs).fst

theorem boost (h : Recorded c q) (hs : Coded c (fun t => (s t).val)) :
    Coded c (fun t => slotBoost (q t).data (s t)) :=
  ((h.edge (h.vert hs)).pr₂ (h.slot hs).snd rawBoost_pr).eq fun _ => rawBoost_eq _ _

theorem earlier (h : Recorded c q) (hi : Coded c (fun t => (i t).val)) :
    Coded c (fun t => (prev (i t)).val) := h.width.pr₂ hi prior_pr

theorem getFrame (h : Recorded c q) (hi : Coded c (fun t => (i t).val)) :
    Coded c (fun t => frame (q t).data (i t)) := (h.edge hi).snd.snd.fst

theorem point (h : Recorded c q) (hi : Coded c (fun t => (i t).val)) :
    Coded c (fun t => (q t).data.p (i t)) := (h.node hi).snd.fst

theorem support (h : Recorded c q) (hi : Coded c (fun t => (i t).val)) :
    Coded c (fun t => (q t).data.b (i t)) := (h.node hi).snd.snd.fst

theorem column (h : Recorded c q) (hi : Coded c (fun t => (i t).val)) :
    Coded c (fun t => (q t).data.column (i t)) := (h.node hi).snd.snd.snd

theorem deep_read (h : Recorded c q) (hs : Coded c (fun t => (s t).val)) :
    Coded c (fun t => deep (q t).data (s t)) := by
  have hi := h.vert hs
  have he := h.edge hi
  have hv := (h.column hi).pr₂ (h.getFrame (h.earlier hi))
    (Primrec₂.mk (Calc.vm Primrec.fst Primrec.snd))
  exact (he.fst.pair (he.snd.fst.pair ((h.boost hs).pair hv))).pr inward_pr

theorem along_read (h : Recorded c q) (hs : Coded c (fun t => (s t).val)) :
    Coded c (fun t => tang (q t).data (s t)) :=
  (h.edge (h.vert hs)).fst.pr₂ (h.boost hs) along_pr

theorem pole_read (h : Recorded c q) (hs : Coded c (fun t => (s t).val))
    (hj : Coded c (fun t => (j t).val)) : Coded c (fun t => pole (q t).data (s t) (j t)) := by
  have hi := h.vert hs
  exact (((h.support hi).pr proj_pr).pr₂ ((h.point hj).pr₂ (h.point hi) vsub_pr)
    pair_pr).pr₂ (h.deep_read hs) (Primrec₂.mk (Calc.vscale Primrec.fst Primrec.snd))

theorem correction (h : Recorded c q) (hs : Coded c (fun t => (s t).val)) (he : Coded c ε) :
    Coded c (fun t => (layout (q t).data (ε t)).correction (s t)) := by
  have hi := h.vert hs
  have hw := (h.point (h.earlier hi)).pr₂ (h.point hi) vsub_pr
  exact (he.pair (hw.pair ((h.support hi).pair
    ((h.along_read hs).pair (h.deep_read hs))))).pr correct_pr
end Recorded

end PolyCircuit
end OpenLoop
end
