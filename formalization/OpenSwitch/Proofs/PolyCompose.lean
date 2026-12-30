module

public import OpenSwitch.Proofs.RunRow

/-!
Compose polynomial transformations on bit strings and transfer correctness of Karp reductions.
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

variable [∀ k, Finite (M.Γ k)]
  {ι : Type} {c : ι → Bits} {s : ι → Bits} {n j t : ι → ℕ} {x : ι → State M}

theorem Row.output (e : M.Γ M.k₁ ≃ Bool)
    (h : Row c M (fun i => endAt M e (s i)) n) (hn : Works c n)
    (hl : ∀ i, (s i).length < n i) : Works c s := by
  have readAt {κ : Type} {d : κ → Bits} (f : κ → ι) (hd : Fast d fun j => c (f j))
      {j : κ → ℕ} (hj : Works d j) (hb : ∀ i, j i < n (f i)) :
      Choices d fun i => (s (f i))[j i]? := by
    have ht : Row d M (fun i => endAt M e (s (f i))) (fun i => n (f i)) :=
      Works.along h f hd
    have hu := (ht.get hj hb).map (fun a => (a.2.2 M.k₁).map e)
    intro a
    refine (hu a).iff fun i => ?_
    simp only [snap,read,end_stack,List.getElem?_map]
    cases (s (f i))[j i]? <;> simp
  have hv : Works c fun i => (s i).length := by
    refine hn.recover _ hl ?_
    intro d hd hj
    have h0 := readAt Sigma.fst hd hj fun z => z.2.isLt
    have h1 := readAt Sigma.fst hd hj.pred (fun i => lt_of_le_of_lt (Nat.sub_le ..) i.2.isLt)
    refine ((h0 none).and (hj.isZero.or (h1 none).not)).iff fun i => ?_
    simp; omega
  refine Works.build hv ?_
  intro d hd hj
  have hw := readAt Sigma.fst hd hj fun z => z.2.isLt.trans (hl _)
  exact (hw.map bit).bool.eq fun z => by simp [bit]

theorem simulate {f : Bits → Bits} (hf : Poly f) : Works write f := by
  obtain ⟨h,hΓ⟩ := hf
  let : ∀ k, Finite (h.tm.Γ k) := hΓ
  let w (s : Bits) := s.length + h.time.eval s.length*reach h.tm
  let N (s : Bits) := w s + 1
  have hs := Works.self Bits
  have ht := hs.length.eval h.time
  have hn : Works write N := (hs.length.add (ht.mul (Works.const (reach h.tm)))).succ
  have hr : Row write h.tm (fun i => endAt h.tm h.outputAlphabet (f i)) N := by
    refine Works.eq (Row.run h.inputAlphabet hs ht hn (fun _ => Nat.succ_pos _)
      (fun _ => Nat.le_succ _)) ?_
    intro s
    dsimp only [id_eq]
    rw [output_ticks h _ _ le_rfl]
  refine hr.output _ hn ?_
  intro s
  have hh := ticks_length (M := h.tm) (beginAt h.tm h.inputAlphabet s) h.tm.k₁
    (h.time.eval s.length)
  rw [output_ticks h _ _ le_rfl,end_stack,List.length_map] at hh
  exact Nat.lt_succ_of_le (hh.trans (Nat.add_le_add_right (start_length ..) _))

end Tableau

theorem karp_trans {P Q R D E : Lang} (h : Karp P D Q) (k : Karp Q E R) : Karp P E R := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,k⟩ := k
  exact ⟨_,((Tableau.simulate hg).comp (Tableau.simulate hf)).poly,
    fun w => ⟨(k _).1,(h w).2.trans (k _).2⟩⟩

end OpenLoop.Timed
end
