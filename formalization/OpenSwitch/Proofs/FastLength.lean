module

public import OpenSwitch.Proofs.FastIter

/-!
A stack routine that counts the bits of a coded input within the polynomial budget.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


open Port

def collect := Cmd.loop a Option.isSome (atom ((Direct.take a).seq (Direct.give b false)))

theorem collect_spec (u v w z : Bits) :
    Run collect (boxes u v w z) (boxes [] (unary u.length ++ v) w z) (2*u.length+1) := by
  induction u generalizing v with
  | nil => exact Run.done _ rfl
  | cons i u ih =>
    rw [List.length_cons,show unary (u.length+1) = unary u.length ++ [false] by
      rw [unary,List.replicate_add]; rfl,List.append_assoc,List.singleton_append]
    refine (Run.more (k := a) (b := Option.isSome) (s := boxes (i::u) v w z) rfl
      (Run.act ((Direct.take a).seq (Direct.give b false)) ?_) (ih (false::v))).mono (by omega)
    simp only [Function.comp_apply,change_a,change_b]; rfl

theorem len_spec (u w z : Bits) :
    Run (collect.seq revBA) (boxes u [] w z) (boxes (unary u.length) [] w z) (4*u.length+2) := by
  have hh := collect_spec u [] w z
  rw [List.append_nil] at hh
  have ht := revBA_spec [] (unary u.length) w z
  simp only [unary_rev,unary_len,List.append_nil] at ht
  exact (hh.seq ht).mono (by omega)

theorem Fast.length {ι : Type} {c f : ι → Bits} (h : Fast c f) :
    Fast c (fun i => unary (f i).length) :=
  h.trans (Fast.make (collect.seq revBA) (by simp only [unary_len]; exact Small.refl _)
    (((Small.const 4).mul (Small.refl _)).add (Small.const 2)) fun _ => len_spec _)

end OpenLoop.Timed
end
