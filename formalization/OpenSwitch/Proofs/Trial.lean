module

public import OpenSwitch.Proofs.Fractions
/-! A trial specifies successful outputs and bounds every proper prefix. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Digit
open GraphCode GraphCode.Code Relation Polynomial

variable {z t u : FractionZ} {P Q R S a b : Poly} {e : ℤ}

variable {c d g : Script} {U V : FractionZ → Prop} {H : Prop}

structure Trial (c : Script) (z : FractionZ) (H : Prop) (U : FractionZ → Prop) : Prop where
  live : H → ∃ y, Run digitMove c z y
  sound : ∀ y, Run digitMove c z y → H ∧ U y
  safe : (∀ y, Run digitMove c z y → Small y) → Safe digitMove Small c z

abbrev Stage (c : Script) (z : FractionZ) (U : FractionZ → Prop) := Trial c z True U
abbrev Dead (c : Script) (z : FractionZ) := Trial c z False (fun _ => True)
abbrev Shows (P Q : Poly) := fun z => Rep z P Q

theorem Trial.map (h : Trial c z H U) (he : ∀ y, U y → V y) : Trial c z H V :=
  ⟨h.live,fun _ hy => ⟨(h.sound _ hy).1,he _ (h.sound _ hy).2⟩,h.safe⟩

theorem Trial.pass (h : Trial c z H U) (hh : H) : Stage c z U :=
  ⟨fun _ => h.live hh,fun y hy => ⟨trivial,(h.sound y hy).2⟩,h.safe⟩

theorem Trial.fail (h : Trial c z H U) (hh : ¬H) : Dead c z :=
  ⟨False.elim,fun _ hy => (hh (h.sound _ hy).1).elim,h.safe⟩

theorem Trial.unreachable (h : Dead c z) : ¬ Run digitMove c z t := fun ht => (h.sound t ht).1

theorem Trial.full (h : Dead c z) : Safe digitMove Small c z :=
  h.safe fun _ ht => (h.sound _ ht).1.elim

theorem Trial.next (h : Stage c z U) (hh : ∀ y, U y → Trial d y H V) :
    Trial (c*d) z H V := by
  constructor
  · intro hH
    obtain ⟨y,hy⟩ := h.live trivial
    obtain ⟨v,hv⟩ := (hh y (h.sound _ hy).2).live hH
    exact ⟨v,run_mul.mpr ⟨y,hy,hv⟩⟩
  · intro w hw
    obtain ⟨y,hy,hv⟩ := run_mul.mp hw
    exact (hh y (h.sound _ hy).2).sound _ hv
  · intro hf
    have hd (y) (hy : Run digitMove c z y) :=
      (hh y (h.sound _ hy).2).safe fun v hv => hf v (run_mul.mpr ⟨y,hy,hv⟩)
    exact (h.safe fun y hy => (hd y hy).start).mul hd

theorem Trial.stop (h : Dead c z) (d : Script) : Dead (c*d) z := by
  refine ⟨False.elim,?_,fun _ => h.full.mul ?_⟩
  · rintro _ hw
    obtain ⟨_,hy,_⟩ := run_mul.mp hw
    exact (h.unreachable hy).elim
  · exact fun _ hy => (h.unreachable hy).elim

structure Choice (g c d : Script) : Prop where
  run : ∀ z y, Run digitMove g z y ↔ Run digitMove c z y ∨ Run digitMove d z y
  safe : ∀ z, Safe digitMove Small c z → Safe digitMove Small d z → Safe digitMove Small g z

theorem Choice.symm (h : Choice g c d) : Choice g d c :=
  ⟨fun z y => (h.run z y).trans or_comm,fun z a b => h.safe z b a⟩

theorem Choice.left (h : Choice g c d) (hc : Trial c z H U) (hd : Dead d z) : Trial g z H U := by
  refine ⟨fun hh => ?_,fun v hv => ?_,fun hf => ?_⟩
  · obtain ⟨v,hv⟩ := hc.live hh
    exact ⟨v,(h.run _ _).mpr (Or.inl hv)⟩
  · exact hc.sound v (((h.run _ _).mp hv).resolve_right hd.unreachable)
  · exact h.safe _ (hc.safe fun v hv => hf v ((h.run _ _).mpr (Or.inl hv))) hd.full

theorem Choice.right (h : Choice g c d) (hc : Dead c z) (hd : Trial d z H U) : Trial g z H U :=
  h.symm.left hd hc

theorem choice_add (c d : Script) : Choice (c+d) c d :=
  ⟨fun _ _ => run_add,fun _ hc hd => hc.add hd⟩

theorem choice_star (c d : Script) : Choice (star c*d) d (c*(star c*d)) := by
  constructor
  · intro z y
    simp only [run_mul,run_star]
    constructor
    · rintro ⟨u,hu,hy⟩
      rcases hu.cases_head with rfl|⟨v,hv,he⟩
      · exact Or.inl hy
      · exact Or.inr ⟨v,hv,u,he,hy⟩
    · rintro (h|⟨v,hv,u,hu,hy⟩)
      · exact ⟨_,.refl,h⟩
      · exact ⟨_,hu.head hv,hy⟩
  · intro z hd hc
    have hh (y) (hy : ReflTransGen (Run digitMove c) z y) :
        Safe digitMove Small c y ∧ Safe digitMove Small d y := by
      rcases hy.cases_head with rfl|⟨u,hu,hv⟩
      · have h₀ : Safe digitMove Small c z := hc.2 false z GraphCode.Path.refl
        exact ⟨h₀,hd⟩
      · have h₀ : Safe digitMove Small (star c*d) u := hc.2 true u
          (Path.one (src := seqSrc) (dst := some) (R := seqR digitMove c (star c*d)) false hu)
        have hs : Safe digitMove Small (star c) u := h₀.2 false u GraphCode.Path.refl
        exact ⟨hs.2 () y (run_star.mpr hv),h₀.2 true y
          (Path.one (src := seqSrc) (dst := some) (R := seqR digitMove (star c) d)
            false (run_star.mpr hv))⟩
    exact (Safe.star hd.start (fun y hy => (hh y hy).1)).mul fun y hy =>
      (hh y (run_star.mp hy)).2

theorem miss (h : Small z) (he : digit z ≠ e) : Dead (del a e b) z :=
  ⟨False.elim,fun _ hy => (he (del_digit hy)).elim,fun _ => ⟨h,fun _ hy =>
    (he (del_digit (a := a) (b := b) hy)).elim⟩⟩

theorem read_one (h : Rep z (X*P) Q) (he : cc P = e) (hb : |e| ≤ 3) :
    let L := Q+a*(X*P)
    let N := P-C e*L
    Stage (del a e b) z (Shows N (L+b*N)) :=
  ⟨fun _ => del_exists _ _ h.norm (h.coeff.trans he), fun _ hy => ⟨trivial,del_out h hy⟩,
    fun hf => ⟨⟨h.norm,by rw [digit,h.coeff,he]; exact hb⟩,hf⟩⟩

end Digit
end OpenLoop
end
