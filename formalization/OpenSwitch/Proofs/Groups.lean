module

public import OpenSwitch.Proofs.RatioSteps
/-! Composition and iteration of complete transfer groups. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Number
open GraphCode GraphCode.Code Relation


variable {c d : Routine} {x w y z n l p q a b : ℕ}

structure Block (c : Routine) (p q : ℕ) : Prop where
  exact : ∀ x w, Exact c (val (x+p) w) (val x (w+q))
  need : ∀ x w z, Run forward c (val x w) z → p ≤ x

theorem Block.out (h : Block c p q) (hr : Run forward c (val x w) z) :
    ∃ y, x = y+p ∧ z = val y (w+q) := by
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (h.need _ _ _ hr)
  rw [add_comm] at hy
  subst x
  exact ⟨y,rfl,(h.exact y w).unique _ hr⟩

theorem Block.comp (h : Block c p q) (g : Block d a b) : Block (c*d) (p+a) (q+b) := by
  constructor
  · intro x w
    rw [show x+(p+a) = x+a+p by omega,← add_assoc w]
    exact (h.exact _ _).comp (g.exact _ _)
  · intro x w z hr
    obtain ⟨y,hy,hz⟩ := run_mul.mp hr
    obtain ⟨l,hl,rfl⟩ := h.out hy
    have := g.need _ _ _ hz
    omega

theorem Block.pow (h : Block c p q) (n : ℕ) : Block (c^n) (p*n) (q*n) := by
  induction n with
  | zero => exact ⟨fun x w => Exact.id (val x w),fun _ _ _ _ => Nat.zero_le _⟩
  | succ n ih =>
    rw [power_succ,mul_add,mul_one,mul_add,mul_one,add_comm (p*n),add_comm (q*n)]
    exact h.comp ih

theorem left_block : Block left 1 3 := by
  refine ⟨stepL,fun x w z h => ?_⟩
  cases x
  · exact (noL _ _ h).elim
  · omega

theorem pump (x w : ℕ) : Exact (right*left^5) (val x (w+1)) (val x (w+15)) :=
  (stepR _ _).comp ((left_block.pow 5).exact _ _)

theorem Block.pump (h : Block c p q) (hq : 0 < q) (r : ℕ) :
    Block (c*(right*left^5)^r) p (q + 14*r) := by
  have hp (x w n) : Exact ((right*left^5)^n) (val x (w+1)) (val x (w+1+14*n)) := by
    induction n generalizing w with
    | zero => exact Exact.id _
    | succ n ih =>
      rw [power_succ,show w+1+14*(n+1) = w+14+1+14*n by omega]
      exact (Number.pump x w).comp (ih (w+14))
  constructor
  · intro x w
    have hh := hp x (w+q-1) r
    rw [Nat.sub_add_cancel (by omega : 1 ≤ w+q),add_assoc] at hh
    exact (h.exact _ _).comp hh
  · intro x w z hr
    obtain ⟨y,hy,_⟩ := run_mul.mp hr
    exact h.need _ _ _ hy

def group (d r : ℕ) := (left*(right*left^5)^r)*left^(14*d-1)

theorem whole_group (d r : ℕ) (hd : 0 < d) :
    Block (group d r) (14*d) (14*(3*d+r)) := by
  have h := (left_block.pump (by decide) r).comp (left_block.pow (14*d-1))
  rw [show 1+1*(14*d-1) = 14*d by omega,show 3+14*r+3*(14*d-1) = 14*(3*d+r) by omega] at h
  exact h

theorem Block.loop_out (h : Block c p q) (hr : Run forward (star c) (val x w) z) :
    ∃ n y, x = y+p*n ∧ z = val y (w+q*n) := by
  have he := run_star.mp hr
  clear hr
  induction he with
  | refl => exact ⟨0,x,rfl,rfl⟩
  | tail _ hg ih =>
    obtain ⟨n,y,hy,rfl⟩ := ih
    obtain ⟨l,hl,rfl⟩ := h.out hg
    exact ⟨n+1,l,by rw [mul_add,mul_one]; omega,by rw [mul_add,mul_one,add_assoc]⟩

theorem Block.loop_in (h : Block c p q) (hx : 12 < val (x+p*n) w) :
    Run forward (star c) (val (x+p*n) w) (val x (w+q*n)) ∧ 12 < val x (w+q*n) := by
  induction n generalizing w with
  | zero => exact ⟨run_star.mpr .refl,hx⟩
  | succ n ih =>
    rw [mul_add,mul_one,← add_assoc] at hx
    obtain ⟨h0,ho⟩ := (h.exact _ _).runs hx
    obtain ⟨h1,he⟩ := ih ho
    rw [mul_add,mul_one,← add_assoc,mul_add,mul_one,show w+(q*n+q)=w+q+q*n by omega]
    exact ⟨run_star.mpr ((run_star.mp h1).head h0),he⟩

end Number
end OpenLoop
end
