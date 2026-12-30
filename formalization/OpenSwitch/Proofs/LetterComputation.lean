module

public import OpenSwitch.Proofs.RationalHeight

/-!
Compute the target rows, planar tables and releases, and assemble the two reductions to planar
words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Letters
variable {D R s x y ξ q : ℚ} {u v : QVec 2} {M : RatMat 2}

variable {h B j : ℕ} {G : Program h DigitOp}

theorem code_pr (P : ℚ) : Primrec (code P) :=
  Primrec.rat_div.comp (Search.rat_pow_pr (Primrec.const P)
    (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
    (Primrec.rat_sub.comp (Primrec.const 1) (Search.rat_pow_pr (Primrec.const P) Primrec.id))

theorem comp_encode {α : Type} [Primcodable α] {T : α → Table m d}
    (h : ∀ i j k, Computable fun e => T e i j k) : Computable fun e => encode (T e) := by
  have ht := comp_ofFn (v := fun e i => rows (T e i))
    (fun i => comp_ofFn (v := fun e j => List.ofFn (T e i j)) (fun j => comp_ofFn (h i j)))
  exact (put_pr.to_comp.comp ((Computable.const m).pair ((Computable.const d).pair ht))).of_eq
    fun e => put_raw (T e)

theorem comp_affine {α : Type} [Primcodable α] {z : α → ℚ} (hz : Computable z)
    (i j : Fin 2) : Computable fun e => affineLetter D (z e) i j := by
  fin_cases i <;> fin_cases j <;> first | exact hz | exact Computable.const _

theorem release_comp {A : ℕ → Table m 2} {c : ℕ → ℚ} (D : ℚ)
    (h : EffectiveTable A) (hc : Computable c) :
    Computable fun e : ℕ × Bits => encode (release D (c e.1) (readRat e.2).1 (A e.1)) := by
  apply comp_encode
  intro i j k
  cases i using Fin.lastCases with
  | last =>
    have hd : Computable fun e : ℕ × Bits => (readRat e.2).1 :=
      (Primrec.fst.comp (readRat_pr.comp Primrec.snd)).to_comp
    simpa [release,appendMode] using comp_affine (D := D)
      (Primrec.rat_add.to_comp.comp (hc.comp Computable.fst)
        (Primrec.rat_mul.to_comp.comp (Computable.const D) hd)) j k
  | cast i => simpa [release,appendMode] using (h.entry i j k).comp (Computable.fst (β := Bits))

namespace Equipment

variable (S : Equipment G B) {φ : ℕ → ℕ}

theorem row_effective : EffectiveVector S.row := by
  rw [EffectiveVector.iff]
  intro i
  fin_cases i
  · exact (Primrec.rat_div.comp (Primrec.const (-1))
      (Primrec.rat_add.comp (Primrec.const _) (code_pr S.P))).to_comp
  · exact Computable.const 1

theorem computable_c (hf : Computable φ) : Computable fun n => S.c (φ n) :=
  Primrec.rat_sub.to_comp.comp (Computable.const _) (Primrec.rat_mul.to_comp.comp
    (Computable.const _) ((code_pr S.P).to_comp.comp hf))

theorem computable_packets (hf : Computable φ) (e : Edge G) (i : Fin 4) (r s : Fin 2) :
    Computable fun n => S.packets (φ n) e i r s := by
  by_cases he : e = .inr 0
  · subst e
    simp only [packet_add,add,addPacket,shiftLetter]
    fin_cases i
    · exact comp_affine (D := S.D) (Primrec.rat_add.to_comp.comp
        (Computable.const _) ((code_pr S.P).to_comp.comp hf)) r s
    all_goals exact Computable.const _
  · simp only [packets,ite_eq_right he]
    exact Computable.const _

theorem table_effective (hf : Computable φ) (hh : ∀ e, 2 ≤ φ e) :
    EffectiveTable fun e => S.table (φ e) := by
  apply effective_of_entries
  intro i r s
  unfold table
  rcases (index G).symm i with j|⟨e,k⟩
  · exact Computable.const _
  · have he (n) : enabled (φ n) e := by cases e <;> simp [enabled,hh]
    simp only [alphabet,he,↓reduceIte]
    exact S.computable_packets hf _ _ _ _

theorem separation (hf : Computable φ) (hh : ∀ e, 2 ≤ φ e)
    (he : ∀ e, Halt e ↔ Terminal G (φ e)) :
    SeparationLetters S.D S.R (fun e => S.table (φ e)) (fun e => S.c (φ e)) := by
  have ht := S.table_effective hf hh
  have hc := S.computable_c hf
  refine ⟨ht,EffectiveRat.iff.mpr hc,_,release_comp S.D ht hc,?_⟩
  intro e δ hd hd'
  exact ⟨S.c_ne (hh _),by simp,S.release_list (hh _) hd hd',S.separated (hh _) hd hd' (he _)⟩

theorem equality (hg : CompleteNat (Terminal G)) :
    ∃ H, EqualityLetters S.D S.R (S.table 0) S.row H := by
  obtain ⟨H,hH,hh⟩ := S.uniform_height
  refine ⟨H,S.basic_list 0,hH,S.row_effective,?_,1,by decide,?_⟩
  · have hx : (fun n => 2 ≤ n ∧ HitsRow (S.table 0) (S.row n)) = Terminal G := by
      funext n
      exact propext ⟨fun ⟨hn,ht⟩ => (S.hits_iff hn).mp ht,
        fun ht => ⟨ht.1,(S.hits_iff ht.1).mpr ht⟩⟩
    rw [hx]
    exact hg
  · exact fun n hn => ⟨(S.row_bounds hn).2.1,(S.row_bounds hn).2.2,hh n hn⟩

end Equipment

theorem letter_source :
    ∃ (h B : ℕ) (G : Program h DigitOp) (_S : Equipment G B) (φ : ℕ → ℕ),
      CompleteNat (Terminal G) ∧ Computable φ ∧ (∀ e, 2 ≤ φ e) ∧
      (∀ e, Halt e ↔ Terminal G (φ e)) := by
  obtain ⟨k,M,ρ,_,ht,_,_,h⟩ := Counter.universal
  obtain ⟨j,I,_,h₁⟩ := Number.number_program M
  obtain ⟨l,G,B,hG,h₂⟩ := Digit.digit_program I
  obtain ⟨S⟩ := equip hG
  have he (e : ℕ) : Halt e ↔ Terminal G (targetNumber (ρ e)) := by
    rw [h₂,and_iff_right (Number.target_ge _),h,h₁]
  exact ⟨l,B,G,S,_,Counter.complete_of_reduction
    ((GraphCode.integer_re I).of_eq fun n => (h₂ n).symm) ht he,
    ht,fun _ => Number.target_ge _,he⟩

end Letters
end OpenLoop
end
