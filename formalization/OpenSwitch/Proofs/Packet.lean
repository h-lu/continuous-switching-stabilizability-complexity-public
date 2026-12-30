module

public import OpenSwitch.Proofs.ChartLimit

/-!
Join two guarded projective charts and insert the intermediate sites for a complete transition.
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

abbrev Packet := Fin 4 → RatMat 2
def place (ξ k : ℚ) : Fin 4 → ℚ := ![ξ,ξ-2*k,ξ-k,ξ+2*k]

structure Crossing (L : Packet) (ξ k x y : ℚ) : Prop where
  run : ∃ a b c : ℚ, Near (ξ-2*k) a ∧ Near (ξ-k) b ∧ Near (ξ+2*k) c ∧
    Moves (L 0) x a ∧ Moves (L 1) a b ∧ Moves (L 2) b c ∧ Moves (L 3) c y

abbrev Posted (D R ξ k : ℚ) (L : Packet) :=
  ∀ i, Guards D R (place ξ k i) (L i)

def Connect (D d a b x y : ℚ) :=
  ∃ q, |q| ≤ 8 ∧ x = (d+D^4*q)/(1+(-D^4*a)*(d+D^4*q)) ∧ y = q/(1+D^4*b*q)

structure Spans (D R s t d k a b : ℚ) (L : Packet) : Prop where
  posted : Posted D R (s+d) k L
  goes : ∀ x y, |d| ≤ 3 → Connect D d a b x y → Crossing L (s+d) k (s+x) (t+y)

variable {k t d a b : ℚ}

abbrev firstChart (D s a : ℚ) : Chart := ⟨s,1,-D^4*a⟩
abbrev lastChart (D t b : ℚ) : Chart := ⟨t,1,D^4*b⟩

theorem make_packet {A B : ℚ → ℚ} {p u v : ℚ → Chart} {H J K : ℚ → ℚ}
    (hp : Approaches p (s+d-2*k)) (hu : Approaches u (s+d-k)) (hv : Approaches v (s+d+2*k))
    (hf : Approaches (fun D => firstChart D s (A D)) s)
    (hl : Approaches (fun D => lastChart D t (B D)) t)
    (hh : Tendsto H smallD (𝓝 1)) (hj : Tendsto J smallD (𝓝 1)) (hk : Tendsto K smallD (𝓝 1))
    (h₁ : ∀ᶠ D in smallD, Guards D R (s+d)
      (letter D d (H D) (firstChart D s (A D)) (p D)))
    (h₂ : ∀ᶠ D in smallD, Guards D R (s+d-2*k) (letter D 0 (J D) (p D) (u D)))
    (h₃ : ∀ᶠ D in smallD, Guards D R (s+d-k) (letter D 0 (K D) (u D) (v D)))
    (h₄ : ∀ᶠ D in smallD, Guards D R (s+d+2*k)
      (letter D 0 1 (v D) (lastChart D t (B D)))) :
    ∀ᶠ D in smallD, ∃ L, Spans D R s t d k (A D) (B D) L := by
  filter_upwards [small_pos,small_limit.eventually (gt_mem_nhds
      (by norm_num : (0:ℚ)<1/2)),hp.regular,hu.regular,hv.regular,hf.safe,hl.safe,
      hh.eventually_ne one_ne_zero,hj.eventually_ne one_ne_zero,hk.eventually_ne one_ne_zero,
      h₁,h₂,h₃,h₄] with D hD hD' hp' hu' hv' hf' hl' hH hJ hK he₁ he₂ he₃ he₄
  let L : Packet := ![letter D d (H D) (firstChart D s (A D)) (p D),
    letter D 0 (J D) (p D) (u D),letter D 0 (K D) (u D) (v D),
    letter D 0 1 (v D) (lastChart D t (B D))]
  refine ⟨L,⟨?_,?_⟩⟩
  · intro i
    fin_cases i
    · exact he₁
    · exact he₂
    · exact he₃
    · exact he₄
  · rintro x y hd ⟨q,hq,rfl,rfl⟩
    change D < 1/2 at hD'
    have sm {z : ℚ} (hz : |z| ≤ 8) : |D*z| ≤ 8*D := by
      rw [abs_mul,abs_of_pos hD,mul_comm]
      exact mul_le_mul_of_nonneg_right hz hD.le
    have hy := hv'.2 (D*q) (sm hq)
    have hx := hu'.2 (D*(D*q)) (sm (by linarith only [hD',sm hq]))
    have hw := hp'.2 (D*(D*(D*q))) (sm (by linarith only [hD',sm (z := D*q) (by linarith only [hD',sm hq])]))
    have hz := hf' (d+D*(D*(D*(D*q)))) (by
      have ha : |D*(D*(D*q))| ≤ 8 := by
        have hb := sm (z := D*q) (by linarith only [hD',sm hq])
        linarith only [hD',sm (z := D*(D*q)) (by linarith only [hD',hb])]
      exact (abs_add_le _ _).trans (by linarith only [hD',hd,sm ha]))
    refine ⟨⟨_,_,_,hw.2,hx.2,hy.2,?_,?_,?_,?_⟩⟩
    · have hh' := letter_moves hD.ne' (show (firstChart D s (A D)).w ≠ 0 from one_ne_zero)
        hH hz hw.1
      simpa only [show D*(D*(D*(D*q)))=D^4*q by ring,Chart.val,firstChart,one_mul] using! hh'
    · simpa only [zero_add] using! letter_moves (d := 0) hD.ne' hp'.1 hJ
        (by rw [zero_add]; exact hw.1) hx.1
    · simpa only [zero_add] using! letter_moves (d := 0) hD.ne' hu'.1 hK
        (by rw [zero_add]; exact hx.1) hy.1
    · have hh' := letter_moves (t := lastChart D t (B D)) (d := 0) hD.ne' hv'.1 one_ne_zero
        (by rw [zero_add]; exact hy.1) (hl' _ hq)
      simpa only [zero_add,Chart.val,lastChart,one_mul] using! hh'

end Letters
end OpenLoop
end
