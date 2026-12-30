module

public import OpenSwitch.Proofs.Cost

/-!
Polynomial-time projections, concatenation, observations and conditional branches on encoded
data.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


namespace Fast
open Port
variable {ι : Type} {c f g : ι → Bits} {b : ι → Bool}

theorem projections (f g : ι → Bits) :
    Fast (fun i => join (f i) (g i)) f ∧ Fast (fun i => join (f i) (g i)) g ∧
    Fast (fun i => join (f i) (g i)) (fun i => f i ++ g i) := by
  let s := fun i => (join (f i) (g i)).length
  have h : Small s fun i => (f i).length := Small.of_le fun i => by simp [s]; omega
  have l : Small s fun i => (g i).length := Small.of_le fun i => by simp [s]
  have hh := (Small.const 4).mul h
  exact ⟨make firstPart h ((hh.add ((Small.const 2).mul l)).add (Small.const 4))
      (fun i => firstPart_spec _ _),
    make secondPart l (hh.add (Small.const 3)) (fun i => secondPart_spec _ _),
    make concat (by simpa only [List.length_append] using h.add l) (hh.add (Small.const 3))
      fun i => concat_spec _ _⟩

theorem left (h : Fast c fun i => join (f i) (g i)) : Fast c f := h.trans (projections f g).1
theorem right (h : Fast c fun i => join (f i) (g i)) : Fast c g := h.trans (projections f g).2.1
theorem append (h : Fast c f) (k : Fast c g) : Fast c (fun i => f i ++ g i) :=
  (h.pair k).trans (projections f g).2.2

theorem tail (h : Fast c f) : Fast c fun i => (f i).tail :=
  h.trans (make (atom (Direct.take a)) (Small.of_le fun i => by simp)
    (Small.const 1) fun _ _ _ => Run.act _ (change_a ..))

theorem observe (h : Fast c f) (t : Option Bool → Bool) :
    Fast c (fun i => [t (f i).head?]) := by
  let out (j : Bool) := erase.seq (atom (Direct.give a j))
  have hv (u w z : Bits) (j : Bool) :
      Run (out j) (boxes u [] w z) (boxes [j] [] w z) (2*u.length+1+1) :=
    (erase_spec u [] w z).seq (Run.act _ (change_a ..))
  apply h.trans
  refine make (.cond a t (out true) (out false)) (Small.const 1)
    ((Small.const 1).add ((((Small.const 2).mul (Small.refl _)).add (Small.const 1)).add
      (Small.const 1))) ?_
  intro i w z
  cases hi : t (f i).head? with
  | false => exact Run.no _ hi (hv _ _ _ _)
  | true => exact Run.yes _ hi (hv _ _ _ _)

def fork (test p q : Cmd) := backup.seq (test.seq (.cond a bit
  (((atom (Direct.take a)).seq (decode x a)).seq p)
  (((atom (Direct.take a)).seq (decode x a)).seq q)))

theorem branch {r : ι → Bits} (ht : Fast c fun i => [b i])
    (hp : Fast (fun k : {i // b i = true} => c k) (fun k => r k))
    (hq : Fast (fun k : {i // b i = false} => c k) (fun k => r k)) : Fast c r := by
  obtain ⟨⟨p₁,h₁⟩,p,p₂,hp⟩ := hp
  obtain ⟨⟨q₁,h₂⟩,q,q₂,hq⟩ := hq
  obtain ⟨u,V,hu⟩ := ht.2
  have hsize : Small (fun i => (c i).length) (fun i => (r i).length) := by
    refine ⟨p₁+q₁,fun i => ?_⟩
    rw [Polynomial.eval_add]
    cases he : b i with
    | true => exact (h₁ ⟨i,he⟩).trans (Nat.le_add_right _ _)
    | false => exact (h₂ ⟨i,he⟩).trans (Nat.le_add_left _ _)
  let n := fun i => (c i).length
  have hl := Small.refl n
  refine make (fork u p q) hsize (((((Small.const 6).mul hl).add (Small.const 7)).add
    (hl.eval V)).add ((hl.eval p₂).add (hl.eval q₂))) ?_
  intro i w z
  have h := hu i (join (c i).reverse w) z
  have ha := (Run.act (s := boxes [b i] [] (join (c i).reverse w) z)
    (Direct.take a) (change_a ..)).seq (restoreX (c i) w z)
  cases he : b i with
  | true =>
    simp only [he] at h ha
    refine ((backup_spec _ _ _).seq (h.seq (Run.yes (k := a) (b := bit) _ rfl (ha.seq (hp ⟨i,he⟩ w z))))).mono ?_
    dsimp [n]; omega
  | false =>
    simp only [he] at h ha
    refine ((backup_spec _ _ _).seq (h.seq (Run.no (k := a) (b := bit) _ rfl (ha.seq (hq ⟨i,he⟩ w z))))).mono ?_
    dsimp [n]; omega

theorem cond (ht : Fast c fun i => [b i]) (hf : Fast c f) (hg : Fast c g) :
    Fast c fun i => if b i then f i else g i :=
  ht.branch ((hf.sub Subtype.val).eq fun k => by rw [ite_eq_left k.2])
    ((hg.sub Subtype.val).eq fun k => by rw [ite_eq_right (by simp [k.2])])

end Fast

end OpenLoop.Timed
end
