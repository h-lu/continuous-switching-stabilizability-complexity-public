module

public import OpenSwitch.Proofs.ArrowCertificate

/-!
Verify arrow encodings and bounded certificates, then transfer hardness from the graph family.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ : Type} {c : ι → Bits} {n j : ι → ℕ} {G : ∀ i, Graph (n i)}
  {M : ∀ i, RatMat (n i)} {a b : ι → ℚ} {r : ι → RawTable}

def arrowForm (w : Bits) (r : RawTable) :=
  0 < r.1 ∧ Symmetric (recoverM r) ∧ recoverB r ≤ recoverA r ∧ 0 < recoverB r ∧
    w = encode (array (recoverM r) (recoverA r) (recoverB r))

def instanceMatrix (r : RawTable) := adjusted (recoverM r) (recoverA r) (recoverB r)

def arrowCheck (w y : Bits) :=
  arrowForm w (capped w) ∧ pairing (instanceMatrix (capped w)) (vector (capped w).1 y) < 0

theorem MatrixTime.sym (h : MatrixTime c M) : Tests c fun i => Symmetric (M i) := by
  unfold Symmetric
  refine Tests.allFin h.len ?_
  intro d hd hj
  have hg := h.along Sigma.fst hd
  refine Tests.allFin hg.len ?_
  intro e he hk
  have hw := hg.along Sigma.fst he
  have hi := hj.along Sigma.fst he
  exact (hw.get (x := fun z => z.1.2) (y := Sigma.snd) hi hk).qeq
    (hw.get (x := Sigma.snd) (y := fun z => z.1.2) hk hi)

theorem Works.instanceMatrix (h : Works c r) :
    MatrixTime c (n := fun i => (r i).1) (fun i => Timed.instanceMatrix (r i)) := by
  refine MatrixTime.make h.fst ?_
  intro κ d f x y hd hx hy
  have hz := h.along f hd
  exact (hz.recoverM.get (x := x) (y := y) hx hy).qsub (hz.recoverA.qmul hz.recoverB)

theorem arrowCheckTime {w y : ι → Bits} (h : Works c w) (k : Works c y) :
    Tests c fun i => arrowCheck (w i) (y i) := by
  have hv := h.capped
  have hg := hv.recoverM
  have ha := hv.recoverA
  have hb := hv.recoverB
  have hh := (Works.const 0).lt hv.fst
  exact (hh.and (hg.sym.and ((hb.qle ha).and (((Works.const 0).qlt hb).and
    (h.sameBits (hg.table ha hb).encode))))).and
    ((hv.instanceMatrix.verify k).qlt (Works.const 0))

theorem arrowBudget : Small (fun w : Bits => w.length) (fun w => budget (instanceMatrix (capped w))) :=
  (Fast.self id).unpack.capped.instanceMatrix.budget.bound

theorem arrowNP {P : Problem} (h : ArrowTest P) : InNP (onArrows P) := by
  obtain ⟨p,hp⟩ := arrowBudget
  refine byCertificate arrowCheck p arrowCheckTime ?_
  intro w
  constructor
  · rintro ⟨n,M,a,b,hn,hm,hab,hb,he,hp'⟩
    change w = encode (array M a b) at he
    subst w
    obtain ⟨y,hy,ht⟩ := short_witness (a := a) (b := b) hn hm
      ((h M a b hn hm hab hb).mp hp')
    refine ⟨y,le_trans ?_ (hp _),?_⟩
    · dsimp only [instanceMatrix]
      rw [capped_encode _ hn (Nat.succ_pos _),a_raw hn,b_raw hn,m_raw]
      exact hy
    · unfold arrowCheck arrowForm instanceMatrix
      rw [capped_encode _ hn (Nat.succ_pos _),a_raw hn,b_raw hn,m_raw]
      exact ⟨⟨hn,hm,hab,hb,rfl⟩,ht⟩
  · rintro ⟨y,_,⟨hn,hm,hab,hb,he⟩,hp⟩
    exact ⟨_,_,_,_,hn,hm,hab,hb,he,(h _ _ _ hn hm hab hb).mpr (any_witness hn hp)⟩

theorem arrowComplete {P : Problem} (h : ArrowTest P) :
    NPComplete (onArrows (fun _ _ _ => True)) (onArrows P) := by
  refine ⟨?_,arrowNP h,graphHard ?_⟩
  · rintro w ⟨n,M,a,b,hn,hm,hab,hb,he,_⟩
    exact ⟨n,M,a,b,hn,hm,hab,hb,he,trivial⟩
  intro n j G hg hj hn
  have hp : 0 < n := by omega
  have hm : Symmetric (graphM G) := fun a b => by simp [graphM,hg.2 a b,eq_comm (a := a)]
  have hb : 0 < graphB j := by exact_mod_cast (graph_b hj).1
  have ha : graphB j ≤ 1 := by exact_mod_cast (graph_b hj).2
  have he : P n (n+1) (graphTable G j) ↔ j ≤ alpha G := by
    refine (h _ _ _ hp hm ha hb).trans ?_
    rw [hg.minimum hp,Rat.cast_one,one_mul,graph_threshold hj (alpha_pos G hp)]
  refine ⟨⟨n,graphM G,1,graphB j,hp,hm,ha,hb,rfl,trivial⟩,
    fun h => ⟨n,graphM G,1,graphB j,hp,hm,ha,hb,rfl,he.mpr h⟩,fun h => ?_⟩
  exact he.mp ((language_encode _ _ hp (Nat.succ_pos _)).mp (onArrows_subset _ _ h))

end OpenLoop.Timed
end
