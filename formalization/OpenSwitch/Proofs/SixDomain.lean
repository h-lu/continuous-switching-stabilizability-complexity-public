module

public import OpenSwitch.Proofs.LiftAlgorithm
public import OpenSwitch.Proofs.Completeness

/-!
Check the strict Metzler input domain and obtain completeness for its restricted language.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}


namespace Calc
open Primrec

def selectMatrix (d : ℕ) (i : ℕ) (w : Bits) : RatMat d :=
  Matrix.of fun j k => entry ((parse w).2.2.getD i []) j.val k.val

theorem select_pr (d i : ℕ) : Primrec (selectMatrix d i) :=
  mat fun j k => entry_pr ((list_getD []).comp (snd.comp (snd.comp parse_pr))
      (const i)) (const j.val) (const k.val)

theorem select_eq (T : Table m d) (i : Fin m) : selectMatrix d i.val (encode T) = T i := by
  ext; simp [selectMatrix,rawTable]

def metzlerShape (k : ℕ) (w : Bits) :=
  (parse w).1 = k ∧ (parse w).2.1 = 6 ∧ ∀ i : Fin k, StrictMetzler (realMat (selectMatrix 6 i.val w))

theorem metzler_pr (k : ℕ) : PrimrecPred (metzlerShape k) :=
  (Primrec.eq.comp (fst.comp parse_pr) (const k)).and
    ((Primrec.eq.comp (fst.comp (snd.comp parse_pr)) (const 6)).and
      (finitePred fun i => strict_pr.comp (select_pr 6 i.val)))

theorem metzler_eq (k : ℕ) (T : Table m d) : metzlerShape k (encode T) ↔ SixMetzler k m d T := by
  simp only [metzlerShape,parse_code,rawTable,SixMetzler]
  constructor
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨rfl,rfl,fun i => by simpa only [select_eq,realize] using h i⟩
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨rfl,rfl,fun i => by rw [select_eq]; exact h i⟩

theorem six_re (k : ℕ) {P : Problem} (h : REPred (language P)) :
    REPred (restricted (SixMetzler k) P) := by
  have he := (Primrec.ite (metzler_pr k) Primrec.id (const [])).to_comp
  have hh : REPred (fun w => language P (if metzlerShape k w then w else [])) := Partrec.comp h he
  apply hh.of_eq
  intro b
  constructor
  · intro hb
    split at hb
    · rename_i ht
      obtain ⟨m,d,T,hm,hd,rfl,hT⟩ := hb
      exact ⟨m,d,T,hm,hd,rfl,(metzler_eq k T).mp ht,hT⟩
    exact (nil_not_language _ hb).elim
  · rintro ⟨m,d,T,hm,hd,rfl,ht,hT⟩
    rw [ite_eq_left ((metzler_eq k T).mpr ht)]
    exact (language_encode P T hm hd).mpr hT

theorem six_complete {T : ℕ → Table m 6} (hm : 0 < m) (hs : SixStructure T) (hl : LowReduction T)
    (c) (hc : ValidClock c) (he : EffectiveClock c) (u) :
    SigmaComplete (domain (SixMetzler m)) (restricted (SixMetzler m) (switching u c)) := by
  have ht (e) : SixMetzler m m 6 (T e) := ⟨rfl,rfl,fun i => ((hs e).1 i).1⟩
  apply sigma_of_halt _ (six_re m (Search.selected_re u hc he none)) hl.1
  · exact fun e => ⟨m,6,T e,hm,by decide,rfl,ht e⟩
  · intro e
    rw [restricted,language_encode _ _ hm (by decide),and_iff_right (ht e)]
    exact ((hl.2 e).2.2.2 c hc |>.2 u).1
  · rintro _ ⟨k,l,L,hk,hl',rfl,hL,_⟩
    exact ⟨k,l,L,hk,hl',rfl,hL⟩

end Calc

end OpenLoop
end
