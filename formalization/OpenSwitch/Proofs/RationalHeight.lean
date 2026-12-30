module

public import OpenSwitch.Proofs.HeightLine

/-!
Obtain an exponential lower bound on nonzero readouts that is uniform in the target integer.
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

def Whole (x : ℚ) := ∃ i : ℤ, (i:ℚ) = x

theorem Whole.mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨i,rfl⟩ := hx; obtain ⟨j,rfl⟩ := hy
  exact ⟨i*j,by simp⟩

theorem Whole.add (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨i,rfl⟩ := hx; obtain ⟨j,rfl⟩ := hy
  exact ⟨i+j,by simp⟩

theorem Whole.sub (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨i,rfl⟩ := hx; obtain ⟨j,rfl⟩ := hy
  exact ⟨i-j,by simp⟩

theorem Whole.one_le (hx : Whole x) (hn : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨i,rfl⟩ := hx
  have hi : i ≠ 0 := by exact_mod_cast hn
  have hh : 1 ≤ |i| := by rw [le_abs]; omega
  exact_mod_cast hh

theorem denominator {I : Type} [Fintype I] (F : I → ℚ) :
    ∃ H : ℕ, 0 < H ∧ ∀ i, Whole (H*F i) := by
  refine ⟨∏ i, (F i).den,Finset.prod_pos fun _ _ => Rat.den_pos _,?_⟩
  intro i
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j => (F j).den) (Finset.mem_univ i)
  rw [hk,Nat.cast_mul,mul_comm _ (F i),← mul_assoc,Rat.mul_den_eq_num]
  exact ⟨(F i).num*k,by simp⟩

theorem product_whole (A : Table m 2) :
    ∃ H : ℕ, 0 < H ∧ ∀ (w : List (Fin m)) i,
      Whole ((H:ℚ)^w.length*((discrete A w).mulVec startLine) i) := by
  obtain ⟨H,hH,h⟩ := denominator (fun p : Fin m × Fin 2 × Fin 2 => A p.1 p.2.1 p.2.2)
  refine ⟨H,hH,?_⟩
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro i; fin_cases i
    · exact ⟨0,by simp [discrete,startLine]⟩
    · exact ⟨1,by simp [discrete,startLine]⟩
  | append_singleton w a ih =>
    intro i
    rw [show discrete A (w++[a]) = A a * discrete A w by simp [discrete],
      ← Matrix.mulVec_mulVec,List.length_append,List.length_singleton,pow_succ]
    let v := (discrete A w).mulVec startLine
    rw [show (A a).mulVec v i = A a i 0*v 0+A a i 1*v 1 by
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]]
    convert ((h (a,i,0)).mul (ih 0)).add ((h (a,i,1)).mul (ih 1)) using 1
    dsimp [v]; ring

theorem height (A : Table m 2) (hs : Whole s) (hr : 4 < R) :
    ∃ H : ℕ, 1 < H ∧ ∀ (w : List (Fin m)) (r : ℚ), 0 < w.length →
      let v := (discrete A w).mulVec startLine
      v 0-s*v 1 ≠ 0 → |v 0-s*v 1| ≤ 2*R*|r| → 1/(H:ℚ)^w.length ≤ |r| := by
  obtain ⟨K,hK,h⟩ := product_whole A
  obtain ⟨C,hC⟩ := exists_nat_gt (2*R)
  have hc : 1 < C := by exact_mod_cast (show 1 < (C:ℚ) by linarith)
  refine ⟨K*C,hc.trans_le (by simpa using (Nat.mul_le_mul_right C hK)),?_⟩
  intro w r hw v hn hb
  have hk : 0 < (K:ℚ) := by exact_mod_cast hK
  have hw' : Whole ((K:ℚ)^w.length*(v 0-s*v 1)) := by
    rw [mul_sub,mul_left_comm _ s]
    exact (h w 0).sub (hs.mul (h w 1))
  have hh := hw'.one_le (mul_ne_zero (pow_pos hk _).ne' hn)
  rw [abs_mul,abs_of_pos (pow_pos hk _)] at hh
  have hc' : 2*R ≤ (C:ℚ)^w.length :=
    hC.le.trans (le_self_pow₀ (by linarith) hw.ne')
  rw [Nat.cast_mul,mul_pow,div_le_iff₀ (by positivity),mul_comm |r|,mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right hc' (abs_nonneg _))) (by positivity))

namespace Equipment
variable {h B : ℕ} {G : Program h DigitOp} (S : Equipment G B)

theorem uniform_height : ∃ H : ℕ, 1 < H ∧ ∀ n, 2 ≤ n →
    ∀ w : List (Fin (size G)), 0 < w.length →
      let r := pairQ (S.row n) ((discrete (S.table 0) w).mulVec startLine)
      r ≠ 0 → 1/(H:ℚ)^w.length ≤ |r| := by
  obtain ⟨H,hH,hh⟩ := height (S.table 0) (shift_site' G.terminal).2 S.rd
  exact ⟨H,hH,fun n hn w hw hr => hh w _ hw (S.limit_ne w) (S.compare_height hn w hr)⟩

end Equipment

end Letters
end OpenLoop
end
