module

public import OpenSwitch.Proofs.Cost

/-!
Iterate a stack program under a unary clock and account for all iterations and intermediate
lengths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Port

def unary (n : ℕ) := List.replicate n false
@[simp] theorem unary_len (n : ℕ) : (unary n).length = n := by simp [unary]
@[simp] theorem unary_zero : unary 0 = [] := rfl
theorem unary_succ (n : ℕ) : unary (n+1) = false :: unary n := List.replicate_succ
@[simp] theorem unary_rev (n : ℕ) : (unary n).reverse = unary n := by simp [unary]

def count (p : Cmd) := Cmd.loop x more ((atom (Direct.take x)).seq p)

def clocked (p : Cmd) := (atom (Direct.give x true)).seq
  ((decode a x).seq ((count p).seq (atom (Direct.take x))))

theorem count_spec {p : Cmd} {u : ℕ → Bits} {n T : ℕ}
    (h : ∀ i, i < n → ∀ w z, Run p (boxes (u i) [] w z) (boxes (u (i+1)) [] w z) T)
    (w z : Bits) :
    Run (count p) (boxes (u 0) [] (unary n ++ true::w) z) (boxes (u n) [] (true::w) z)
      (n*(2+T)+1) := by
  induction n generalizing u with
  | zero =>
    rw [zero_mul,zero_add]
    exact Run.done _ rfl
  | succ n ih =>
    rw [unary_succ,List.cons_append]
    have ht := ih (u := fun j => u (j+1)) (fun i hi => h _ (by omega))
    exact (Run.more (k := x) (b := more) (s := boxes (u 0) [] (false::(unary n++true::w)) z)
      rfl ((Run.act (Direct.take x) (change_x ..)).seq (h 0 (Nat.succ_pos _) _ _)) ht).mono
      (by rw [Nat.succ_mul]; omega)

theorem clocked_spec {p : Cmd} {u : ℕ → Bits} {n T : ℕ}
    (h : ∀ i, i < n → ∀ w z, Run p (boxes (u i) [] w z) (boxes (u (i+1)) [] w z) T)
    (w z : Bits) :
    Run (clocked p) (boxes (join (unary n) (u 0)) [] w z) (boxes (u n) [] w z)
      (n*(4+T)+5) := by
  have hr := decode_spec a x (fun j k => boxes j [] k z) (fun _ _ => rfl)
    (fun _ _ _ => change_x ..) (fun _ _ => change_a ..) (unary n) (true::w) (u 0)
  rw [unary_rev,unary_len] at hr
  refine ((Run.act (Direct.give x true) (change_x ..)).seq (hr.seq ((count_spec h w z).seq
    (Run.act (Direct.take x) (change_x ..))))).mono ?_
  rw [Nat.mul_add,Nat.mul_add]
  omega

abbrev Stage {ι : Type} (n : ι → ℕ) := Σ i, Fin (n i)
abbrev Interval {ι : Type} (n : ι → ℕ) := Σ i, Fin (n i+1)

theorem Fast.iter {ι : Type} {c : ι → Bits} {n : ι → ℕ} (hn : Fast c fun i => unary (n i))
    {u : ι → ℕ → Bits} (h₀ : Fast c fun i => u i 0)
    (hs : Small (fun z : Interval n => (c z.1).length) (fun z => (u z.1 z.2.val).length))
    (ht : Fast (fun z : Stage n => u z.1 z.2.val) (fun z => u z.1 (z.2.val+1))) :
    Fast c fun i => u i (n i) := by
  obtain ⟨q,hq⟩ := hs
  obtain ⟨p,r,hp⟩ := ht.2
  have hc := hn.pair h₀
  have hlen : Small (fun i => (c i).length) n := by simpa only [unary_len] using hn.size
  obtain ⟨v,hv⟩ := hc.2
  obtain ⟨s,hv⟩ := hv
  let m := fun i => (c i).length
  have hu : Small m (fun i => (u i (n i)).length) :=
    ⟨q,fun i => hq ⟨i,Fin.last _⟩⟩
  refine Fast.make (.seq v (clocked p)) hu (((Small.refl m).eval s).add
    ((hlen.mul ((Small.const 4).add (((Small.refl m).eval q).eval r))).add (Small.const 5))) ?_
  intro i w z
  refine (hv i w z).seq (clocked_spec (u := u i) ?_ w z)
  intro j hj a b
  exact (hp ⟨i,j,hj⟩ a b).mono (eval_le r (hq ⟨i,j,by omega⟩))

end OpenLoop.Timed
end
