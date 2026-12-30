module

public import OpenSwitch.Proofs.BoostBound

/-!
Accumulate lower bounds along a circuit and choose the gain large enough for uniform expansion.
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

def toll (B : RatMat 3) : ℚ := 1/(2*B 0 0)
def fee (b : LetterBlock) : ℚ := ((b.after++b.takeOp::b.before).map toll).prod
def cover (b : Fin m → LetterBlock) : ℚ := ((List.ofFn b).map fee).prod

theorem one_expands : Expands 1 1 := by
  intro X hx; simpa

theorem toll_valid (B : RatMat 3) (h : IsBoost B) :
    0 < toll B ∧ toll B ≤ 1 ∧ Expands (realMat B) (toll B) := by
  have hh := (form_of_boost h).1
  obtain ⟨v,θ,hv,ht,he⟩ := h
  have hc : (B 0 0:ℝ) = Real.cosh θ := congrFun (congrFun he 0) 0
  unfold toll
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  rw [he]; push_cast; rw [hc]; exact boost_coarse hv ht

theorem tolls (l : List (RatMat 3)) (h : ∀ B ∈ l, IsBoost B) :
    0 < (l.map toll).prod ∧ (l.map toll).prod ≤ 1 ∧
    Expands (realMat l.reverse.prod) (l.map toll).prod := by
  induction l with
  | nil => simp [one_expands]
  | cons b l ih =>
    obtain ⟨hb,h⟩ := List.forall_mem_cons.mp h
    obtain ⟨hp,hl,he⟩ := ih h
    obtain ⟨hb',hh,he'⟩ := toll_valid b hb
    rw [List.map_cons,List.prod_cons,List.reverse_cons,List.prod_append,List.prod_singleton,realMat_mul]
    refine ⟨mul_pos hb' hp,(mul_le_mul hh hl hp.le zero_le_one).trans (by simp),?_⟩
    rw [Rat.cast_mul,mul_comm]
    exact he.mul he' (by exact_mod_cast hp.le)

theorem fee_ok {b : LetterBlock} (h : BlockFor M b) :
    0 < fee b ∧ fee b ≤ 1 ∧ Expands (realMat (actQ M)) (fee b) := by
  obtain ⟨hl,⟨a,c,_,hc,_,he⟩,_,hf⟩ := h
  have hh : ∀ B ∈ b.before ++ b.takeOp::b.after, IsBoost B := by
    intro B hB
    simp only [List.mem_append,List.mem_cons] at hB
    rcases hB with h|rfl|h
    · exact hl _ (List.mem_append_left _ h)
    · exact ⟨_,_,by simp [length₂,Fin.sum_univ_two],hc,he⟩
    · exact hl _ (List.mem_append_right _ h)
  have ht := tolls _ hh
  rw [List.reverse_append,List.reverse_cons,List.prod_append,List.prod_append,List.prod_singleton,
    (actQ_eq_iff _).mp hf] at ht
  simpa only [fee,List.map_append,List.map_cons,List.prod_append,List.prod_cons,mul_assoc,mul_comm,
    mul_left_comm] using ht

theorem lower_list {A : Table m 2} (b : Fin m → LetterBlock)
    (h : ∀ i, BlockFor (A i) (b i)) (l : List (Fin m)) :
    let r := (l.map fun i => fee (b i)).prod
    0 < r ∧ r ≤ 1 ∧ ∀ p, List.Sublist p l → Expands (realMat (actQ (discrete A p))) r := by
  induction l with
  | nil =>
    simp [discrete,one_expands]
  | cons a l ih =>
    obtain ⟨hp,hl,hh⟩ := ih
    obtain ⟨ha,ha',he⟩ := fee_ok (h a)
    rw [List.map_cons,List.prod_cons]
    refine ⟨mul_pos ha hp,(mul_le_mul ha' hl hp.le zero_le_one).trans (by simp),?_⟩
    intro p hsub
    cases hsub with
    | cons _ hs =>
      apply (hh _ hs).mono
      exact_mod_cast (mul_le_of_le_one_left hp.le ha')
    | cons_cons _ hs =>
      simp only [discrete,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
        List.prod_append,List.prod_singleton,actQ_mul,realMat_mul,Rat.cast_mul]
      rw [mul_comm (↑(fee (b a)) : ℝ)]
      exact (hh _ hs).mul he (by exact_mod_cast hp.le)

def gainSize (K : ℕ) (b : Fin m → LetterBlock) :=
  K + 2 + ⌈2 / (cover b)^2⌉₊

theorem enough {A : Table m 2} (b : Fin m → LetterBlock)
    (h : ∀ i, BlockFor (A i) (b i)) (K : ℕ) :
    K ≤ gainSize K b ∧ 1 < gainSize K b ∧ Doubles A (gainSize K b) := by
  let G := gainSize K b
  have hg : 1 < G := by unfold G gainSize; omega
  have hp : (1:ℚ) < G := by exact_mod_cast hg
  have hh := lower_list b h (List.finRange m ++ List.finRange m)
  have ht : ((List.finRange m ++ List.finRange m).map fun i => fee (b i)).prod = (cover b)^2 := by
    simp [cover,List.ofFn_eq_map,pow_two,Function.comp_def]
  rw [ht] at hh
  obtain ⟨hr,_,he⟩ := hh
  have hk : (2:ℚ) ≤ (G:ℚ)^4 * (cover b)^2 := by
    rw [← div_le_iff₀ hr]
    exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr
      (show ⌈2 / (cover b)^2⌉₊ ≤ G by unfold G gainSize; omega)).trans
        (le_self_pow₀ hp.le (by decide)))
  refine ⟨by unfold gainSize; omega,hg,?_⟩
  intro p hs X hx
  have ha := ((he p hs).smul (by positivity : 0 ≤ (G:ℝ)^4)).mono
    (show 2 ≤ (G:ℝ)^4 * ((↑(cover b)^2 : ℚ):ℝ) by exact_mod_cast hk)
  simpa only [Matrix.smul_mulVec,actQ_eq] using (ha X hx).2

end PolyCircuit
end OpenLoop
end
