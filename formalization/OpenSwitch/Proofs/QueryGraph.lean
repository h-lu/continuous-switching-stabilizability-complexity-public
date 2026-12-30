module

public import OpenSwitch.Proofs.TestTiles

/-!
Compute the conflict graph of the local verification constraints and its independent-set
threshold.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Turing TM2
namespace Tableau
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
variable {M : FinTM2}

namespace Task
variable (q : Task M)
def count := (q.time+1)*q.width
theorem count_ge : 2 ≤ q.count :=
  q.wide.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

variable [Fintype (Tile M)]
def order := q.count * Fintype.card (Tile M)
theorem count_le : q.count ≤ q.order := Nat.le_mul_of_pos_right _ Fintype.card_pos
def label : Fin q.order ≃ q.Slot × Tile M :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Fintype.equivFin _).symm)

def C (x : q.Slot) (a : Tile M) (y : q.Slot) (b : Tile M) :=
  q.rule x.1 x.2 a y.1 y.2 b
def graph := Conflict.graph q.label q.C
theorem simple : Simple q.graph := Conflict.simple .. 
theorem alpha_iff : q.count ≤ alpha q.graph ↔ ∃ z, q.fits z := by
  have hc : q.count = Fintype.card q.Slot := by simp [count,Slot]
  rw [hc,graph,Conflict.correct q.label q.C (hc ▸ q.count_ge)]
  exact exists_congr fun z => ⟨fun hv t j u k => hv (t,j) (u,k),
    fun hv x y => hv x.1 x.2 y.1 y.2⟩
end Task

variable {v : Bits → Bool} (h : Verifier v) (p : Cost)
  {ι : Type} {c : ι → Bits} {s : ι → Bits}

theorem countTime (hs : Works c s) : Works c fun i => (query h p (s i)).count :=
  (timeTime h p hs).succ.mul (widthTime h p hs)

variable [Fintype (Tile h.tm)]

theorem orderTime (hs : Works c s) : Works c fun i => (query h p (s i)).order :=
  (countTime h p hs).mul (Works.const _)

variable {x y : ∀ i, Fin (query h p (s i)).order}

theorem nodeTime (hs : Works c s) (hx : Works c fun i => (x i).val) :
    (Works c fun i => ((query h p (s i)).label (x i)).1.1.val) ∧
    (Works c fun i => ((query h p (s i)).label (x i)).1.2.val) ∧
    (∀ a, Tests c fun i => ((query h p (s i)).label (x i)).2 = a) := by
  have hk := Works.const (c := c) (Fintype.card (Tile h.tm))
  have hl := hx.div hk
  refine ⟨hl.div (widthTime h p hs),hl.mod (widthTime h p hs),fun a => ?_⟩
  let e := Fintype.equivFin (Tile h.tm)
  refine ((hx.mod hk).same (Works.const (e a).val)).iff ?_
  intro i
  change (finProdFinEquiv.symm (x i)).2.val = (e a).val ↔
    e.symm (finProdFinEquiv.symm (x i)).2 = a
  rw [← Fin.ext_iff,Equiv.symm_apply_eq]

theorem jointTime (hs : Works c s) (hx : Works c fun i => (x i).val)
    (hy : Works c fun i => (y i).val) :
    Tests c fun i => (query h p (s i)).C ((query h p (s i)).label (x i)).1 ((query h p (s i)).label (x i)).2
      ((query h p (s i)).label (y i)).1 ((query h p (s i)).label (y i)).2 := by
  obtain ⟨ht,hj,ha⟩ := nodeTime h p (x := x) hs hx
  obtain ⟨hu,hk,hb⟩ := nodeTime h p (x := y) hs hy
  refine Tests.byFinite (P := fun i a => (query h p (s i)).C ((query h p (s i)).label (x i)).1 a
    ((query h p (s i)).label (y i)).1 ((query h p (s i)).label (y i)).2) ha ?_
  intro a
  exact Tests.byFinite (P := fun i b => (query h p (s i)).C ((query h p (s i)).label (x i)).1 a
    ((query h p (s i)).label (y i)).1 b) hb fun b => ruleTime h p hs ht hj a hu hk b

theorem edgeTime (hs : Works c s) (hx : Works c fun i => (x i).val)
    (hy : Works c fun i => (y i).val) :
    Works c fun i => (query h p (s i)).graph (x i) (y i) := by
  obtain ⟨ht,hj,_⟩ := nodeTime h p (x := x) hs hx
  obtain ⟨hu,hk,_⟩ := nodeTime h p (x := y) hs hy
  have he : Tests c (fun i => ((query h p (s i)).label (x i)).1 = ((query h p (s i)).label (y i)).1) :=
    ((ht.same hu).and (hj.same hk)).iff fun _ => by simp [Prod.ext_iff,Fin.ext_iff]
  have hxy : Tests c fun i => x i = y i := (hx.same hy).iff fun _ => Fin.ext_iff.symm
  have ha : Tests c fun i => Conflict.allowed (query h p (s i)).label (query h p (s i)).C (x i) (y i) :=
    hxy.or (he.not.and ((jointTime h p (x := x) (y := y) hs hx hy).and
      ((jointTime h p (x := y) (y := x) hs hy hx).and
        ((jointTime h p (x := x) (y := x) hs hx hx).and
          (jointTime h p (x := y) (y := y) hs hy hy)))))
  exact ha.not.dec

theorem graphTime (hs : Works c s) :
    GraphTime c (n := fun i => (query h p (s i)).order) (fun i => (query h p (s i)).graph) := by
  refine GraphTime.make (orderTime h p hs) ?_
  intro κ e r x y he hx hy
  exact edgeTime h p (x := x) (y := y) (hs.along r he) hx hy

end Tableau

end OpenLoop.Timed
end
