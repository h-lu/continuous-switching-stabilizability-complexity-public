module

public import OpenSwitch.Proofs.Codec
public import OpenSwitch.Proofs.Products

/-!
# Effective scalar translation

The program is total, including on malformed arguments. Correctness on encoded
tables uses only the proved round trip and preservation of both dimensions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

open Primrec

def shiftRows (q : ℚ) (d : ℕ) (M : Rows) : Rows :=
  tab d fun i => tab d fun j => entry M i j - (if i = j then q else 0)

def shiftData (q : ℚ) (R : RawTable) : RawTable :=
  (R.1,R.2.1,R.2.2.map (shiftRows q R.2.1))

def shiftProgram (x : Bits × Bits) : Bits := put (shiftData (readRat x.1).1 (parse x.2))

theorem shiftRows_pr {α : Type} [Primcodable α] {q : α → ℚ} {d : α → ℕ} {M : α → Rows}
    (hq : Primrec q) (hd : Primrec d) (hM : Primrec M) :
    Primrec fun a => shiftRows (q a) (d a) (M a) := by
  unfold shiftRows
  refine tab_pr hd (Primrec₂.mk ?_)
  refine tab_pr (hd.comp fst) (Primrec₂.mk ?_)
  exact rat_sub.comp (entry_pr (hM.comp (fst.comp fst)) (snd.comp fst) snd)
    (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd) (hq.comp (fst.comp fst)) (const 0))

theorem shiftData_pr : Primrec₂ shiftData := by
  apply Primrec₂.mk
  have h := snd (α := ℚ) (β := RawTable)
  exact (fst.comp h).pair (((fst.comp snd).comp h).pair
    (list_map (g := fun p => shiftRows p.1 p.2.2.1) ((snd.comp snd).comp h)
      (Primrec₂.mk (shiftRows_pr (fst.comp fst) ((fst.comp snd).comp (h.comp fst)) snd))))

theorem shiftProgram_pr : Primrec shiftProgram :=
  put_pr.comp (shiftData_pr.comp (fst.comp (readRat_pr.comp fst)) (parse_pr.comp snd))

theorem shiftRows_rows (q : ℚ) (M : RatMat d) :
    shiftRows q d (rows M) = rows (M - q • (1 : RatMat d)) := by
  simp only [shiftRows,tab_eq,entry_rows]
  unfold rows
  congr 1
  ext i : 1
  congr 1
  ext j : 1
  by_cases h : i = j <;> simp [Fin.val_inj,h]

theorem shift_program (L : Table m d) (q : ℚ) :
    shiftProgram (ratCode q,encode L) = encode (shifted q L) := by
  have h : shiftData q (rawTable L) = rawTable (shifted q L) := by
    simp [shiftData,rawTable,List.map_ofFn,Function.comp_def,shiftRows_rows,shifted]
  simp only [shiftProgram,readRat_alone,parse_code,h,put_raw]

theorem exp_scalar (s : ℝ) :
    NormedSpace.exp (s • (1 : Mat d)) = Real.exp s • (1 : Mat d) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
    Real.exp_eq_exp_ℝ, NormedSpace.map_exp (algebraMap ℝ (Mat d)) (continuous_algebraMap _ _)]

theorem flow_scalar (s t : ℝ) :
    flow (s • (1 : Mat d)) t = Real.exp (s*t) • (1 : Mat d) := by
  rw [flow,smul_smul,mul_comm,exp_scalar]

theorem flow_translate (s t : ℝ) (B : Mat d) :
    flow (B+s • (1 : Mat d)) t = Real.exp (s*t) • flow B t := by
  rw [flow, smul_add, Matrix.exp_add_of_commute _ _
    (((Commute.one_right _).smul_right s).smul_right t), ← flow, ← flow, flow_scalar,
    mul_smul_comm,mul_one]

def translate (s : ℝ) (L : Family m d) : Family m d := fun i => L i + s • (1 : Mat d)

def shiftWord (s : ℝ) (w : Word d) : Word d := w.map fun a => (a.1,a.2 + s • 1)

@[simp] theorem elapsed_shiftWord (s : ℝ) (w : Word d) : elapsed (shiftWord s w) = elapsed w := by
  simp [shiftWord,elapsed,Function.comp_def]

theorem endpoint_shiftWord (s : ℝ) (w : Word d) :
    endpoint (shiftWord s w) = Real.exp (s * elapsed w) • endpoint w := by
  induction w with
  | nil => simp [shiftWord]
  | cons a w ih =>
    rw [show shiftWord s (a :: w) = (a.1,a.2+s • 1) :: shiftWord s w from rfl,
      endpoint_cons,endpoint_cons,ih,flow_translate,smul_mul_smul_comm,elapsed_cons,
      ← Real.exp_add, ← mul_add, add_comm (elapsed w)]

theorem Legal.shiftWord {c : Timing} {w : Word d} {L : Family m d}
    {u : Control} (hw : Legal L u c w) (s : ℝ) :
    Legal (translate s L) u c (OpenLoop.shiftWord s w) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨ht,hh⟩ := hw x hx
  refine ⟨ht,?_⟩
  cases u with
  | listed =>
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,by simp [translate,hi]⟩
  | hull =>
    obtain ⟨p,hp,he⟩ := hh
    exact ⟨p,hp,by simp only [translate,he,mix,smul_add,Finset.sum_add_distrib,
      ← Finset.sum_smul,hp.2,one_smul]⟩

theorem realize_shifted (q : ℚ) (L : Table m d) :
    realize (shifted q L) = translate (-(q:ℝ)) (realize L) := by
  ext i j k
  by_cases h : j = k <;>
    simp [realize,realMat,shifted,translate,h,sub_eq_add_neg]

variable [NeZero d]

theorem translate_le_all (hm : 0 < m) (L : Family m d) (s : ℝ) (u : Control)
    {c : Timing} (hc : ValidClock c) :
    optimal (translate s L) u c ≤ optimal L u c + s := by
  rw [← sub_le_iff_le_add]
  apply (norm_glb hm L u hc).2
  rintro _ ⟨w,hw,ht,rfl⟩
  have h := (hw.shiftWord s).optimal_le_norm hm (by simpa using ht)
  rw [elapsed_shiftWord, endpoint_shiftWord, norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Real.log_mul (Real.exp_pos _).ne'
      (endpoint_norm_pos w).ne',Real.log_exp,add_div,mul_div_cancel_right₀ _ ht.ne'] at h
  linarith

theorem translate_le (hm : 0 < m) (L : Family m d) (s : ℝ) {c : Timing} (hc : ValidClock c) :
    optimal (translate s L) .listed c ≤ optimal L .listed c + s :=
  translate_le_all hm L s .listed hc

theorem optimal_translate_clock (hm : 0 < m) (L : Family m d) (s : ℝ) (u : Control)
    {c : Timing} (hc : ValidClock c) : optimal (translate s L) u c = optimal L u c + s := by
  apply le_antisymm (translate_le_all hm L s u hc)
  have h := translate_le_all hm (translate s L) (-s) u hc
  have he : translate (-s) (translate s L) = L := by ext; simp [translate]
  rw [he] at h
  linarith

theorem optimal_translate (hm : 0 < m) (L : Family m d) (s : ℝ) (u : Control) :
    optimal (translate s L) u .free = optimal L u .free + s :=
  optimal_translate_clock hm L s u trivial

theorem free_shift_iff (hm : 0 < m) (L : Table m d) (q : ℚ) (u : Control) :
    optimal (realize L) u .free < (q : ℝ) ↔ Stable (realize (shifted q L)) u .free := by
  rw [stable_iff_optimal (c := .free) hm trivial,realize_shifted,optimal_translate hm]
  rw [← sub_eq_add_neg,sub_neg]

end OpenLoop
end
