module

public import OpenSwitch.Proofs.NullRead

/-!
Use opposite supports and repeated edges to exclude a nonzero common readout kernel.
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

variable {ε : ℚ} {x y : Vec 2} {t : ℝ}

theorem dual_components {w b : QVec 2} (hw : w ≠ 0) (hb : b ≠ 0) (hp : pairQ b w=0)
    (h₁ : lin w x = 0) (h₂ : lin b x = 0) : x = 0 := by
  have hm := (Rat.cast_pos (K := ℝ)).mpr (pair_pos hw)
  have hn := (Rat.cast_pos (K := ℝ)).mpr (pair_pos hb)
  have ho := congrArg (fun t : ℚ => (t:ℝ)) hp
  simp only [pair_real,Rat.cast_zero] at hm hn ho
  simp only [lin,dotProduct,Fin.sum_univ_two] at hm hn ho h₁ h₂
  have hd : asReal w 0 * asReal b 1 - asReal w 1 * asReal b 0 ≠ 0 := by
    intro he
    have ht := mul_pos hm hn
    have h : (asReal w 0 * asReal b 1 - asReal w 1 * asReal b 0)^2 +
        (asReal b 0 * asReal w 0 + asReal b 1 * asReal w 1)^2 = 0 := by rw [he,ho]; norm_num
    linarith only [h,ht]
  ext i
  apply mul_left_cancel₀ hd
  fin_cases i
  · change _ * x 0 = _ * 0
    linear_combination asReal b 1 * h₁ - asReal w 1 * h₂
  · change _ * x 1 = _ * 0
    linear_combination asReal w 0 * h₂ - asReal b 0 * h₁

theorem two_equations {θ t a b : ℝ} (ht : 0 < θ)
    (h : t+(Real.cosh θ-1)*a+Real.sinh θ*b = 0)
    (g : Real.sinh θ*a+(Real.cosh θ-1)*b = 0) :
    2*a=t ∧ 2*(Real.cosh θ-1)*b= -Real.sinh θ*t := by
  have hh := Real.cosh_sq_sub_sinh_sq θ
  constructor
  · apply mul_left_cancel₀ (sub_pos.mpr (Real.one_lt_cosh.mpr ht.ne')).ne'
    linear_combination -(Real.cosh θ-1)*h + Real.sinh θ*g + a*hh
  · linear_combination Real.sinh θ*h - (Real.cosh θ-1)*g + b*hh

theorem null_x (ha : FixedData A P) (he : 0 < ε)
    (hq : P.edge (P.vertex s) = finalEdge m P.E)
    (hz : (rectReal ((circuit P ε).V s)).mulVec (pack5 t x 0) = 0) :
    let i := P.vertex s
    let z := x-t • asReal (P.p i)
    t * lin (P.b i) z ≤ 0 ∧ (t=0 → x=0) := by
  have ht := Real.log_pos (show 1 < (P.E:ℝ) by exact_mod_cast energy ha)
  have hc := sub_pos.mpr (Real.one_lt_cosh.mpr ht.ne')
  have hs := Real.sinh_pos_iff.mpr ht
  obtain ⟨γ,hγ,h₁,h₂⟩ := null_quiet ha (v := ![-1,0]) hq hz
  specialize h₂ 0
  simp only [spaceError,Matrix.mulVec_zero,sub_zero,Matrix.cons_val_zero,Pi.zero_apply,
    Rat.cast_neg,Rat.cast_one,neg_one_mul,zero_add,neg_eq_zero] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := two_equations ht h₁ h₂
  obtain ⟨hw,hb,ho⟩ := geometry ha (P.vertex s)
  have hp := Rat.cast_pos (K := ℝ) |>.mpr (pair_pos hb)
  have hr := Rat.cast_pos (K := ℝ) |>.mpr (pair_pos hw)
  have hε := Rat.cast_pos (K := ℝ) |>.mpr he
  rw [coeff_eq] at h₃ h₄
  constructor
  · have hl := congrArg (t * ·) h₄
    apply nonpos_of_mul_nonpos_left _ (show
      0 < 2*(Real.cosh (Real.log P.E)-1)*(ε:ℝ)⁻¹*(pairQ (P.b (P.vertex s)) (P.b (P.vertex s)):ℝ)⁻¹*γ⁻¹
      by positivity)
    linarith only [hl,mul_nonneg hs.le (sq_nonneg t)]
  · rintro rfl
    simp only [zero_smul,sub_zero,mul_zero] at h₃ h₄
    apply dual_components hw hb ho
    · exact (mul_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (by norm_num))).resolve_left
        (inv_ne_zero hr.ne')
    · have h₅ := (mul_eq_zero.mp h₄).resolve_left (by positivity)
      have h₆ := (mul_eq_zero.mp h₅).resolve_right (inv_ne_zero hγ.ne')
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h₆).resolve_left (by positivity))).resolve_left
        (by positivity)

def Repeats (P : Preset m n h) := ∀ i, P.edge (opp i) = P.edge i

theorem repeats_setup (b : Fin m → LetterBlock) (G : ℕ) (E : ℚ) :
    Repeats (setup b G E) := rebuilt_opp _

theorem parallel_signs {a b v : QVec 2}
    (hp : 0 < pairQ v (b-a)) (h : t * lin v (x-t • asReal a) ≤ 0)
    (h' : t * lin (-v) (x-t • asReal b) ≤ 0) : t=0 := by
  have hh := Rat.cast_pos (K := ℝ) |>.mpr hp
  rw [pair_real,show asReal (b-a) = asReal b-asReal a by ext; simp [asReal],
    dotProduct_sub] at hh
  rw [lin,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
  rw [lin,show asReal (-v) = -asReal v by ext; simp [asReal],neg_dotProduct,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at h'
  by_contra hn
  linarith only [mul_pos (sq_pos_of_ne_zero hn) hh,h,h']

theorem opposite_support (ha : FixedData A P) (i : Fin n) :
    0 < pairQ (P.b i) (P.p (opp i)-P.p i) := by
  have hn := ha.2.2.2.1.1
  have hd := ha.2.2.2.1.2.1
  have hh := opp_val ha.2.2.2.1.2.1 i
  have hi : opp i ≠ i := fun he => by rw [he] at hh; split at hh <;> omega
  have hj : opp i ≠ prev i := by
    intro he
    have ht := next_cases (prev_next i)
    rw [← he] at ht
    split at hh <;> omega
  exact (ha.2.2.2.2.1.2.2.2 i _ (prev_next i)).2 _ hi hj

theorem no_kernel (ha : FixedData A P) (hr : Repeats P) (he : 0 < ε)
    (z : Vec 5) (hz : ∀ s, (rectReal ((circuit P ε).V s)).mulVec z = 0) : z = 0 := by
  let t := z 0
  let x := ![z 1,z 2]
  let y := ![z 3,z 4]
  have heta : z = pack5 t x y := by ext i; fin_cases i <;> rfl
  rw [heta] at hz ⊢
  have hs := ha.2.2.2.1
  have hb := root_edge hs hs.2.2.1
  obtain ⟨s,hq⟩ := y_slot hs
  have hy : y=0 := by
    obtain ⟨_,_,_,h₁⟩ := null_quiet ha (v := ![-1,0]) hb (hz P.root)
    obtain ⟨_,_,_,h₂⟩ := null_quiet ha hq (hz s)
    ext i; fin_cases i
    · change y 0 = 0
      simpa using h₂ 0
    · change y 1 = 0
      simpa using h₁ 1
  rw [hy] at hz ⊢
  obtain ⟨h₁,hx⟩ := null_x ha he hb (hz _)
  obtain ⟨s,⟨hv,_⟩,_⟩ := hs.2.2.2.2.2.2 (opp (base P)) false (Or.inl rfl)
  have hh : P.edge (P.vertex s) = finalEdge m P.E := by rw [hv,hr _]; exact hb
  have h₂ := (null_x ha he hh (hz _)).1
  obtain ⟨_,ho⟩ := ha.2.2.2.2.1.2.1
  rw [hv,(ho (base P) (opp (base P)) rfl).2.1] at h₂
  have ht := parallel_signs (opposite_support ha (base P)) h₁ h₂
  rw [hx ht,ht]
  ext i; fin_cases i <;> rfl

end PolyCircuit
end OpenLoop
end
