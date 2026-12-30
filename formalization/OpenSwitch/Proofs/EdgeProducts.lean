module

public import OpenSwitch.Proofs.EdgeRuns

/-!
Identify the products realized by individual letters, half circuits and complete laps.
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

variable {p : List (Fin m)} {T : RatMat 3}

theorem letter_run (i : Fin m) {B : LetterBlock} (hb : BlockFor (A i) B) :
    PlaysEdges (letterEdges i B) p T ↔ p.Sublist [i] ∧ T=actQ (discrete A p) := by
  have he := (actQ_eq_iff _).mp hb.2.2.2
  simp only [letterEdges,plays_append,common_run,plays_single]
  constructor
  · rintro ⟨_,_,_,_,⟨_,_,_,_,⟨rfl,rfl⟩,⟨b,_,rfl,rfl⟩,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    cases b <;> simp [signpost,action,← mul_assoc,hb.2.2.1,he]
  · rintro ⟨hp,rfl⟩
    rcases List.sublist_singleton.mp hp with rfl|rfl
    · exact ⟨_,_,_,_,⟨_,_,_,_,⟨rfl,rfl⟩,⟨false,Or.inl rfl,rfl,rfl⟩,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,
        by simp [action,← mul_assoc,hb.2.2.1]⟩
    · exact ⟨_,_,_,_,⟨_,_,_,_,⟨rfl,rfl⟩,⟨true,Or.inr rfl,rfl,rfl⟩,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,
        by simp [action,← mul_assoc,he]⟩

theorem letters_run {B : Fin m → LetterBlock} (hb : ∀ i, BlockFor (A i) (B i)) (r : List (Fin m)) :
    PlaysEdges (r.flatMap fun i => letterEdges i (B i)) p T ↔
      p.Sublist r ∧ T=actQ (discrete A p) := by
  induction r generalizing p T with
  | nil => simp [PlaysEdges]; aesop
  | cons i r ih =>
    rw [List.flatMap_cons,plays_append]
    simp only [letter_run i (hb i),ih]
    constructor
    · rintro ⟨p,q,_,_,⟨hp,rfl⟩,⟨hq,rfl⟩,rfl,rfl⟩
      exact ⟨hp.append hq,by rw [disc_append,actQ_mul]⟩
    · rintro ⟨hp,rfl⟩
      obtain ⟨p,q,rfl,hp,hq⟩ := List.sublist_append_iff.mp (show p.Sublist ([i]++r) from hp)
      exact ⟨_,_,_,_,⟨hp,rfl⟩,⟨hq,rfl⟩,rfl,by rw [disc_append,actQ_mul]⟩

theorem amp_run (G : ℕ) (he : 0 < E) :
    PlaysEdges (amplificationEdges m G E) p T ↔ p=[] ∧ T=(G:ℚ)^2 • (1 : RatMat 3) := by
  simp [PlaysEdges,amplificationEdges,allow,signpost,action,
    smul_smul,mul_assoc,← sq]
  rw [← mul_assoc (axisBoost E ![0,-1]),axis_inverse' he,one_mul,axis_inverse he]
  intro _; rfl

theorem half_run (ha : FixedData A P) :
    PlaysEdges (halfEdges P) p T ↔
      p.Sublist (List.finRange m) ∧ T=(P.G:ℚ)^2 • actQ (discrete A p) := by
  have he : 0 < P.E := lt_of_le_of_lt (sq_nonneg _) ha.2.1
  rw [halfEdges,plays_append]
  simp only [letters_run ha.2.2.1,amp_run P.G he]
  simp

theorem full_run (ha : FixedData A P) :
    PlaysEdges ((turn n).map P.edge) p T ↔
      p.Sublist (List.finRange m++List.finRange m) ∧ T=(P.G:ℚ)^4 • actQ (discrete A p) := by
  rw [schedule ha.2.2.2.1,plays_append]
  simp only [half_run ha]
  constructor
  · rintro ⟨p,q,_,_,⟨hp,rfl⟩,⟨hq,rfl⟩,rfl,rfl⟩
    exact ⟨hp.append hq,by
      rw [disc_append,actQ_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_add]⟩
  · rintro ⟨hp,rfl⟩
    obtain ⟨p,q,rfl,hp,hq⟩ := List.sublist_append_iff.mp hp
    exact ⟨_,_,_,_,⟨hp,rfl⟩,⟨hq,rfl⟩,rfl,by
      rw [disc_append,actQ_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_add]⟩

theorem lap_run (ha : FixedData A P) {w : List (Fin h)} (hw : Lap P w) :
    (labels P w).Sublist (List.finRange m++List.finRange m) ∧
    discrete (operation P) w=(P.G:ℚ)^4 • actQ (discrete A (labels P w)) := by
  apply (full_run ha).mp
  rw [← hw]; exact run_slots ha.2.2.2.1 w

theorem run_lap (ha : FixedData A P) (hp : p.Sublist (List.finRange m++List.finRange m)) :
    ∃ w, Lap P w ∧ labels P w=p ∧ discrete (operation P) w=(P.G:ℚ)^4 • actQ (discrete A p) :=
  slots_run ha.2.2.2.1 _ ((full_run ha).mpr ⟨hp,rfl⟩)

end PolyCircuit
end OpenLoop
end
