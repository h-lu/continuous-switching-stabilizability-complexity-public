module

public import OpenSwitch.Proofs.Groups
/-! Counting groups modulo a prime and checking both turning points. -/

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

structure Loops (c : Routine) (p q : ℕ) (P : ℕ → Prop) : Prop where
  out : ∀ x w z, Run forward c (val x w) z →
    ∃ n y, P n ∧ x = y + p*n ∧ z = val y (w+q*n)
  runs : ∀ x w n, P n → 12 < val (x+p*n) w →
    Run forward c (val (x+p*n) w) (val x (w+q*n)) ∧ 12 < val x (w+q*n)

theorem Block.any (h : Block c p q) : Loops (star c) p q (fun _ => True) := by
  constructor
  · intro x w z hr
    obtain ⟨n,y,hx,hz⟩ := h.loop_out hr
    exact ⟨n,y,trivial,hx,hz⟩
  · exact fun _ _ _ _ => h.loop_in

def unaligned (c : Routine) (a : ℕ) :=
  select fun i : {i : Fin a // i.val ≠ 0} => star (c^a) * c^(i.val.val)

theorem Block.unaligned (h : Block c p q) (a : ℕ) (ha : 0 < a) :
    Loops (Number.unaligned c a) p q (fun n => ¬ a ∣ n) := by
  constructor
  · intro x w z hr
    obtain ⟨i,hi⟩ := run_select.mp hr
    obtain ⟨y,hy,hz⟩ := run_mul.mp hi
    obtain ⟨n,l,hl,rfl⟩ := (h.pow a).loop_out hy
    obtain ⟨m,hm,rfl⟩ := (h.pow i.val.val).out hz
    refine ⟨i.val.val+a*n,m,?_,?_,?_⟩
    · intro hd
      have he := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.val.isLt] at he
      exact i.property he
    · subst l; rw [hl]; ring
    · congr 1; ring
  · intro x w n hn hx
    let i : {i : Fin a // i.val ≠ 0} :=
      ⟨⟨n%a,Nat.mod_lt _ ha⟩,fun h => hn (Nat.dvd_of_mod_eq_zero h)⟩
    have he : n = i.val.val + a * (n/a) := (Nat.mod_add_div n a).symm
    have hh (z r : ℕ) : z + r*n = z + r*i.val.val + (r*a)*(n/a) := by
      calc
        _ = z + r*(i.val.val + a*(n/a)) := congrArg (fun t => z+r*t) he
        _ = _ := by ring
    rw [hh] at hx
    obtain ⟨hr,ho⟩ := (h.pow a).loop_in hx
    obtain ⟨hs,hout⟩ := ((h.pow i.val.val).exact _ _).runs ho
    rw [hh w q,show w+q*i.val.val+q*a*(n/a) = w+q*a*(n/a)+q*i.val.val by ring,hh x p]
    exact ⟨run_select.mpr ⟨i,run_mul.mpr ⟨_,hr,hs⟩⟩,hout⟩

def turnX : Routine := atom (.residue 2 1)
def turnW : Routine := atom (.residue 3 1) + atom (.residue 3 2)

theorem turn_x : Run forward turnX (val x w) y ↔ x = 0 ∧ y = val x w := by
  change (0 < (2:ℕ) ∧ y%2 = 1 ∧ val x w = y) ↔ _
  constructor
  · rintro ⟨_,h,rfl⟩
    cases x with
    | zero => exact ⟨rfl,rfl⟩
    | succ x =>
      have he : val (x+1) w = 2 * val x w := by simp [val,pow_succ]; ring
      rw [he] at h; omega
  · rintro ⟨rfl,rfl⟩
    have := val_no_two w
    exact ⟨by decide,by omega,rfl⟩

theorem turn_w : Run forward turnW (val x w) y ↔ w = 0 ∧ y = val x w := by
  rw [turnW,run_add]
  change ((0 < (3:ℕ) ∧ y%3 = 1 ∧ val x w = y) ∨
    (0 < (3:ℕ) ∧ y%3 = 2 ∧ val x w = y)) ↔ _
  cases w with
  | zero => have := val_no_three x; omega
  | succ w =>
    have he : val x (w+1) = 3 * val x w := by simp [val,pow_succ]; ring
    rw [he]; omega

theorem right_out (h : Run forward (star right) (val x w) y) :
    ∃ n r, w = r+n ∧ y = val (x+5*n) r := by
  rw [run_star] at h
  induction h with
  | refl => exact ⟨0,w,rfl,rfl⟩
  | tail _ hv ih =>
    obtain ⟨n,r,he,rfl⟩ := ih
    cases r with
    | zero => exact (noR _ _ hv).elim
    | succ r =>
      refine ⟨n+1,r,by omega,?_⟩
      rw [(stepR _ _).unique _ hv,show x+5*n+5 = x+5*(n+1) by omega]

theorem right_in (h : 12 < val x w) : Run forward (star right) (val x w) (val (x+5*w) 0) := by
  rw [run_star]
  induction w generalizing x with
  | zero => exact .refl
  | succ w ih =>
    obtain ⟨hr,ho⟩ := (stepR x w).runs h
    rw [show x+5*(w+1) = x+5+5*w by omega]
    exact (ih ho).head hr

def finish (c : Routine) := c * (turnX * (star right * turnW))

theorem finish_run {P : ℕ → Prop} (h : Loops c p q P) (hx : 12 < val x 0) :
    Run forward (finish c) (val x 0) z ↔
      ∃ n, P n ∧ x = p*n ∧ z = val (5*(q*n)) 0 := by
  constructor
  · intro hr
    obtain ⟨y,hy,hg⟩ := run_mul.mp hr
    obtain ⟨n,l,hp,hx',rfl⟩ := h.out _ _ _ hy
    obtain ⟨u,hu,hg⟩ := run_mul.mp hg
    obtain ⟨rfl,rfl⟩ := turn_x.mp hu
    obtain ⟨v,hv,hv'⟩ := run_mul.mp hg
    obtain ⟨r,b,he,rfl⟩ := right_out hv
    obtain ⟨rfl,rfl⟩ := turn_w.mp hv'
    simp only [zero_add] at he hx' ⊢
    exact ⟨n,hp,hx',by rw [he]⟩
  · rintro ⟨n,hp,rfl,rfl⟩
    have hh := h.runs 0 0 n hp (by simpa using hx)
    simp only [zero_add] at hh
    have hg := right_in hh.2
    rw [zero_add] at hg
    exact run_mul.mpr ⟨_,hh.1,run_mul.mpr ⟨_,turn_x.mpr ⟨rfl,rfl⟩,
      run_mul.mpr ⟨_,hg,turn_w.mpr ⟨rfl,rfl⟩⟩⟩⟩

end Number
end OpenLoop
end
