module

public import OpenSwitch.Proofs.FiniteTime
public import OpenSwitch.Proofs.ConflictGraph

/-!
Decide the local constraints of the verification tableau and compute its dimensions in
polynomial time.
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

abbrev Verifier (v : Bits → Bool) :=
  TM2ComputableInPolyTime (id : Bits → Bits) id (fun w => [v w])

variable {v : Bits → Bool} (h : Verifier v) (p : Cost)
  {ι : Type} {c : ι → Bits} {s : ι → Bits} {t j u k : ι → ℕ}

theorem offsetTime (hj : Works c j) (w : Bits) : Works c fun i => offset (j i) w := by
  induction w with
  | nil => exact hj
  | cons b w ih => cases b; exact ih.pred; exact ih.succ

theorem widthTime (hs : Works c s) : Works c (fun i => (query h p (s i)).width) :=
  ((hs.frame.length.add (hs.length.eval p)).add
    (((hs.frame.length.add (hs.length.eval p)).eval h.time).mul (Works.const _))).add (Works.const _)

theorem timeTime (hs : Works c s) : Works c (fun i => (query h p (s i)).time) :=
  (hs.frame.length.add (hs.length.eval p)).eval h.time

theorem fixedTime (hs : Works c s) (ht : Works c t) (hj : Works c j) (a : Tile h.tm) :
    Tests c fun i => (query h p (s i)).fixed (t i) (j i) a := by
  have ha : Tests c (fun i => a.now = initial h.tm h.inputAlphabet (j i) a.ink) := by
    refine hj.isZero.split ?_ ?_
    · exact (Tests.const (a.now = initial h.tm h.inputAlphabet 0 a.ink)).iff fun i => by rw [i.2]
    · exact (Tests.const (a.now = initial h.tm h.inputAlphabet 1 a.ink)).iff fun i => by
        simp [initial,i.2]
  have hb : Tests c (fun i => a.now = snap (endAt h.tm h.outputAlphabet [true]) (j i)) := by
    refine hj.isZero.split ?_ ?_
    · exact (Tests.const (a.now = snap (endAt h.tm h.outputAlphabet [true]) 0)).iff fun i => by rw [i.2]
    · refine (Tests.const (a.now = snap (endAt h.tm h.outputAlphabet [true]) 1)).iff fun i => ?_
      have he : snap (endAt h.tm h.outputAlphabet [true]) 1 =
          snap (endAt h.tm h.outputAlphabet [true]) (j i) := by
        refine Prod.ext rfl ?_
        simp [last_bit,i.2]
      rw [he]
  exact (ht.isZero.imp (((hj.lt hs.frame.length).imp (hs.frame.optionBit hj a.ink)).and
    ((((hs.frame.length.add (hs.length.eval p)).le hj).imp (Tests.const _)).and ha))).and
    ((ht.same (timeTime h p hs)).imp hb)

theorem checkTime (hs : Works c s) (hj : Works c j) (b : Symbol h.tm.Γ)
    (hk : Works c k) (a : Tile h.tm) :
    Tests c fun i => (query h p (s i)).check (j i) b (k i) a :=
  (((widthTime h p hs).le hj).imp (Tests.const _)).and ((hj.same hk).imp (Tests.const _))

theorem rowTime (hs : Works c s) (hj : Works c j) (a : Tile h.tm) (hk : Works c k) (b : Tile h.tm) :
    Tests c fun i => (query h p (s i)).row (j i) a (k i) b := by
  unfold Task.row
  refine Tests.forFinite fun w => ?_
  exact (checkTime h p hs (Works.const _) _ hk b).and
    (checkTime h p hs (offsetTime hj _) _ hk b)

theorem ruleTime (hs : Works c s) (ht : Works c t) (hj : Works c j) (a : Tile h.tm)
    (hu : Works c u) (hk : Works c k) (b : Tile h.tm) :
    Tests c fun i => (query h p (s i)).rule (t i) (j i) a (u i) (k i) b :=
  (fixedTime h p hs ht hj a).and
    ((ht.isZero.imp (hu.isZero.imp ((hj.lt hk).imp (Tests.const _)))).and
    (((ht.same hu).imp (rowTime h p hs hj a hk b)).and
    ((ht.succ.same hu).imp ((hj.same hk).imp (Tests.const _)))))

end Tableau

end OpenLoop.Timed
end
