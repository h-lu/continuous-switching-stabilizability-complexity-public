module

public import OpenSwitch.Proofs.Paths

/-!
Split closed walks into complete laps and relate their choices to the visited slots.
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

variable {w z : List (Fin h)} {ε : ℚ}
abbrev Lap (P : Preset m n h) (w : List (Fin h)) := w.map P.vertex = turn n

theorem March.stop_eq (hw : March P j w) : stop P j w = go j w.length := by
  induction w generalizing j with
  | nil => simp [stop]
  | cons s w ih =>
    obtain ⟨he,ht⟩ := march_step.mp hw
    rw [stop,ih ht,next_iff.mp he,go_add,add_comm,List.length_cons]

theorem march_iff : March P j w ↔ ∀ i, ∀ h : i < w.length, P.vertex w[i] = go j (i+1) := by
  induction w generalizing j with
  | nil => simp
  | cons s w ih =>
    rw [march_step,next_iff,ih]
    constructor
    · rintro ⟨he,ht⟩ ( _ | i) hi
      · exact he
      rw [List.getElem_cons_succ,ht,he,go_add,Nat.add_comm 1]
    · intro ht
      have he := ht 0 (by simp)
      refine ⟨he,fun i hi => ?_⟩
      change P.vertex s = go j 1 at he
      rw [he,go_add,Nat.add_comm 1]
      exact ht (i+1) (by simpa)

theorem lap_iff (hs : FixedSlots P) : Lap P w ↔ March P (base P) w ∧ w.length = n := by
  have hb : (base P).val = 0 := hs.2.2.1
  have hh (i : ℕ) (hi : i < n) : (turn n)[i]'(by simpa) = go (base P) (i+1) := by
    rw [nth_turn (⟨i,hi⟩ : Fin n)]
    apply Fin.ext
    simp [go,hb]
  constructor
  · intro hl
    have he : w.length = n := by simpa using congrArg List.length hl
    refine ⟨march_iff.mpr (fun i hi => ?_),he⟩
    have hr := hh i (by omega)
    unfold Lap at hl
    simpa only [← hl,List.getElem_map] using hr
  · rintro ⟨hw,he⟩
    refine List.ext_getElem (by simp [he]) (fun i hi ht => ?_)
    rw [List.getElem_map,march_iff.mp hw i _,hh i (by simpa using ht)]

theorem Lap.end_eq (hs : FixedSlots P) (hw : Lap P w) : stop P (base P) w = base P := by
  obtain ⟨ha,hb⟩ := (lap_iff hs).mp hw
  rw [ha.stop_eq,hb,go_n]

theorem split_lap (hs : FixedSlots P) (hw : March P (base P) w) (hl : n ≤ w.length) :
    ∃ u z, w=u++z ∧ Lap P u ∧ March P (base P) z ∧ z.length < w.length := by
  obtain ⟨hu,hz⟩ := march_append.mp (show March P (base P) (w.take n++w.drop n) by simpa)
  have hlap := (lap_iff hs).mpr (show March P (base P) (w.take n) ∧ (w.take n).length=n from
    ⟨hu,by simp [min_eq_left hl]⟩)
  rw [hlap.end_eq hs] at hz
  exact ⟨_,_,(List.take_append_drop n w).symm,hlap,hz,by
    rw [List.length_drop]; have := hs.1; omega⟩

theorem closed_length (hs : FixedSlots P) (hw : March P (base P) w)
    (he : stop P (base P) w = base P) : w=[] ∨ n ≤ w.length := by
  rw [hw.stop_eq] at he
  have hh : (base P).val = 0 := hs.2.2.1
  have hm := congrArg Fin.val he
  simp only [go,hh,zero_add] at hm
  by_cases ht : w.length < n
  · rw [Nat.mod_eq_of_lt ht] at hm
    exact Or.inl (List.length_eq_zero_iff.mp hm)
  exact Or.inr (le_of_not_gt ht)

theorem March.closed (hs : FixedSlots P) (hw : March P (base P) w)
    (he : stop P (base P) w = base P) :
    Forward (circuit P ε) (base P) w ∧ moves (circuit P ε) (base P) w = w.length ∧
      takenLetters P (base P) w = labels P w := by
  rw [forward_iff,walk_append,he,move_count,taken_eq,route_append,he,hw.route_eq hs.1]
  simp [route,base,hw.walk]

theorem selector (hs : FixedSlots P) :
    ∃ pick : Fin n → Bool → Fin h,
      ∀ i b, Enabled P i b → P.vertex (pick i b) = i ∧ P.alt (pick i b) = b := by
  have he (i) (b) : ∃ s, Enabled P i b → P.vertex s = i ∧ P.alt s = b := by
    by_cases hh : Enabled P i b
    · obtain ⟨s,hv,_⟩ := hs.2.2.2.2.2.2 i b hh; exact ⟨s,fun _ => hv⟩
    · exact ⟨P.root,fun h => (hh h).elim⟩
  exact Classical.skolem.mp (fun i => Classical.skolem.mp (he i))

theorem visits (hs : FixedSlots P) (ε : ℚ) : IndependentVisits P (circuit P ε) := by
  obtain ⟨pick,hp⟩ := selector hs
  let path (b : Fin n → Bool) := (List.ofFn fun i => pick i (b i)).rotateLeft 1
  let picks (b : Fin n → Bool) := (turn n).filterMap fun i => signpost (P.edge i) (b i)
  have hi (l : List (Fin n → Bool)) (hl : ∀ b ∈ l, ∀ i, Enabled P i (b i)) :
      March P (base P) (l.flatMap path) ∧ stop P (base P) (l.flatMap path) = base P ∧
      (l.flatMap path).length = n*l.length ∧ labels P (l.flatMap path) = l.flatMap picks := by
    induction l with
    | nil => simp [stop,labels]
    | cons b l ih =>
      obtain ⟨hb,hl⟩ := List.forall_mem_cons.mp hl
      have hv (i) := (hp i _ (hb i)).1
      have ha (i) := (hp i _ (hb i)).2
      have hw : Lap P (path b) := by
        unfold Lap path
        rw [turn_map,List.map_map]
        simp [Function.comp_def,hv]
      have ht : labels P (path b) = picks b := by
        unfold labels path picks
        rw [turn_map,List.filterMap_map]
        simp [Function.comp_def,tag,hv,ha]
      obtain ⟨hm,he,hn,hh⟩ := ih hl
      obtain ⟨hx,hy⟩ := (lap_iff hs).mp hw
      rw [List.flatMap_cons,march_append,stop_append,hw.end_eq hs,List.length_append,hn,hy,
        List.length_cons,Nat.mul_succ,Nat.add_comm n]
      exact ⟨⟨hx,hm⟩,he,rfl,(List.filterMap_append.trans (congrArg₂ (· ++ ·) ht hh))⟩
  refine ⟨pick,hp,fun l hl => ?_⟩
  obtain ⟨hm,he,hn,hh⟩ := hi l hl
  obtain ⟨hx,hy,hz⟩ := hm.closed (ε := ε) hs he
  exact ⟨hx,hy.trans hn,hz.trans hh⟩

end PolyCircuit
end OpenLoop
end
