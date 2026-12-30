module

public import OpenSwitch.Proofs.Homogeneous

/-!
Encode signed real inputs by nonnegative weights and invert the strict test on the simplex.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace StrictReal
open Timed


def slots (P : SumR ℕ) := 2*weight P + 1
def component (x : ℕ → ℝ) (j : ℕ) :=
  if j = 0 then 1 else
  if j % 2 = 1 then max (x ((j-1)/2)) 0 else max (-x ((j-2)/2)) 0

@[simp] theorem component_zero (x : ℕ → ℝ) : component x 0 = 1 := by simp [component]
@[simp] theorem component_plus (x : ℕ → ℝ) (i : ℕ) : component x (plusAt i) = max (x i) 0 := by
  simp [component,plusAt,show (2*i+1)%2=1 by omega]
@[simp] theorem component_minus (x : ℕ → ℝ) (i : ℕ) : component x (minusAt i) = max (-x i) 0 := by
  simp [component,minusAt]
theorem component_nn (x : ℕ → ℝ) (j : ℕ) : 0 ≤ component x j := by
  unfold component; split_ifs <;> simp

theorem bounded_support (P : SumR ℕ) : Supported (weight P) P := by
  rintro ⟨z,l⟩ ht i hi
  have he := wt_mem ht
  have hh := wt_mem hi
  simp only [wt_pair,wt_int,wt_nat] at he hh
  omega

theorem signed_witness (P : SumR ℕ) (x : ℕ → ℝ) :
    ∃ p : Vec (slots P), Simplex p ∧ 0 < baseValue p ∧ val P (unpackPoint p) = val P x := by
  let u := fun j : Fin (slots P) => component x j
  let b := ∑ j, u j
  let z : Fin (slots P) := ⟨0,Nat.succ_pos _⟩
  have h0 : u z = 1 := component_zero _
  have hb : 0 < b := Finset.sum_pos' (fun _ _ => component_nn ..)
    ⟨z,Finset.mem_univ _,by rw [h0]; norm_num⟩
  let p := fun j => u j / b
  have he : baseValue p = 1/b := by
    have h (j : Fin (slots P)) : j.val = 0 ↔ j = z := ⟨fun h => Fin.ext h,by rintro rfl; rfl⟩
    simp [baseValue,h,ite_mul,p,h0]
  refine ⟨p,⟨fun j => div_nonneg (component_nn ..) hb.le,?_⟩,he.symm ▸ (by positivity : 0 < 1/b),?_⟩
  · unfold p
    rw [← Finset.sum_div]; exact div_self hb.ne'
  · apply agree
    intro a ha i hi
    have hk := bounded_support P a ha i hi
    let v : Fin (slots P) := ⟨plusAt i,by unfold slots plusAt; omega⟩
    let w : Fin (slots P) := ⟨minusAt i,by unfold slots minusAt; omega⟩
    have hv (j : Fin (slots P)) : j.val = plusAt i ↔ j = v := ⟨fun h => Fin.ext h,by rintro rfl; rfl⟩
    have hw (j : Fin (slots P)) : j.val = minusAt i ↔ j = w := ⟨fun h => Fin.ext h,by rintro rfl; rfl⟩
    have hg : probe p i = p v - p w := by
      have hc (b : Prop) [Decidable b] : ((if b then 1 else 0 : ℚ):ℝ) = if b then 1 else 0 :=
        by split <;> simp
      simp [probe,selector,hv,hw,sub_mul,hc,ite_mul,Finset.sum_sub_distrib]
    rw [unpackPoint,hg,he]
    simp only [p,u,v,w,component_plus,component_minus]
    field_simp
    rcases le_total 0 (x i) with h|h
    · rw [max_eq_left h,max_eq_right (by linarith)]; ring
    · rw [max_eq_right h,max_eq_left (by linarith)]; ring

theorem total_iff {P : SumR ℕ} (h : Low 10 P) :
    (∃ p : Vec (slots P), Simplex p ∧ total P p < 1) ↔ ∃ x, val P x < 0 := by
  constructor
  · rintro ⟨p,hp,ht⟩
    exact ⟨_,((negative_test h hp).mp ht).2⟩
  · rintro ⟨x,hx⟩
    obtain ⟨p,hp,hb,he⟩ := signed_witness P x
    exact ⟨p,hp,(negative_test h hp).mpr ⟨hb,he.trans_lt hx⟩⟩

end StrictReal
end OpenLoop
end
