module

public import OpenSwitch.Proofs.LanguageTime

/-!
Prove prefix uniqueness for the frozen syntax and construct expression and formula codes
efficiently.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


instance : Glyph ExprR := ⟨termCode⟩
instance : Glyph FormR := ⟨formulaCode⟩

variable {ι : Type} {c : ι → Bits} {x y : ι → ExprR} {f g : ι → FormR}

theorem term_prefix (x y : ExprR) (s t : Bits) (h : termCode x ++ s = termCode y ++ t) :
    x = y ∧ s = t := by
  induction x generalizing y s t with
  | integer n =>
    cases y <;> simp [termCode] at h
    simpa using congrArg readInt h
  | var n =>
    cases y <;> simp [termCode] at h
    simpa using congrArg readNat h
  | add x z ix iz | mul x z ix iz =>
    cases y <;> simp [termCode] at h
    obtain ⟨rfl,h2⟩ := ix _ _ _ h
    obtain ⟨rfl,rfl⟩ := iz _ _ _ h2
    exact ⟨rfl,rfl⟩

theorem form_prefix (x y : FormR) (s t : Bits) (h : formulaCode x ++ s = formulaCode y ++ t) :
    x = y ∧ s = t := by
  induction x generalizing y s t with
  | eq x z | lt x z =>
    cases y <;> simp [formulaCode] at h
    obtain ⟨rfl,h2⟩ := term_prefix _ _ _ _ h
    obtain ⟨rfl,rfl⟩ := term_prefix _ _ _ _ h2
    exact ⟨rfl,rfl⟩
  | neg x ih =>
    cases y <;> simp [formulaCode] at h
    obtain ⟨rfl,rfl⟩ := ih _ _ _ h
    exact ⟨rfl,rfl⟩
  | conj x z ix iz | disj x z ix iz =>
    cases y <;> simp [formulaCode] at h
    obtain ⟨rfl,h2⟩ := ix _ _ _ h
    obtain ⟨rfl,rfl⟩ := iz _ _ _ h2
    exact ⟨rfl,rfl⟩

theorem term_inj : Function.Injective termCode := fun x y h =>
  (term_prefix _ _ [] [] (by rw [h])).1
theorem form_inj : Function.Injective formulaCode := fun x y h =>
  (form_prefix _ _ [] [] (by rw [h])).1

theorem etr_code (p : FormR) : ETR (formulaCode p) ↔ ∃ x, holdsR x p := by
  constructor
  · rintro ⟨q,h,hq⟩; exact form_inj h ▸ hq
  · exact fun h => ⟨p,rfl,h⟩

namespace Works
theorem expr {x : ι → ExprR} (h : Works c (fun i => termCode (x i))) : Works c x := h.raw
theorem form {x : ι → FormR} (h : Works c (fun i => formulaCode (x i))) : Works c x := h.raw
theorem term (h : Works c x) : Works c (fun i => termCode (x i)) := h.fast.unpack
theorem formula (h : Works c f) : Works c (fun i => formulaCode (f i)) := h.fast.unpack

theorem atomZ {z : ι → ℤ} (h : Works c z) : Works c fun i => ExprR.integer (z i) :=
  (Fast.const [false,false]).append h.intCode.raw
theorem atomN {u : ι → ℕ} (h : Bin c u) : Works c fun i => ExprR.var (u i) :=
  (Fast.const [false,true]).append h.bits.frame.raw
theorem atom {u : ι → ℕ} (h : Works c u) : Works c fun i => ExprR.var (u i) := atomN h.bin

theorem plus (h : Works c x) (k : Works c y) : Works c (fun i => ExprR.add (x i) (y i)) :=
  ((Fast.const [true,false]).append h.fast).append k.fast
theorem times (h : Works c x) (k : Works c y) : Works c (fun i => ExprR.mul (x i) (y i)) :=
  ((Fast.const [true,true]).append h.fast).append k.fast
theorem equal (h : Works c x) (k : Works c y) : Works c (fun i => FormR.eq (x i) (y i)) :=
  ((Fast.const [false,false,false]).append h.fast).append k.fast
theorem less (h : Works c x) (k : Works c y) : Works c (fun i => FormR.lt (x i) (y i)) :=
  ((Fast.const [false,false,true]).append h.fast).append k.fast
theorem deny (h : Works c f) : Works c (fun i => FormR.neg (f i)) :=
  (Fast.const [false,true,false]).append h.fast
theorem both (h : Works c f) (k : Works c g) : Works c (fun i => FormR.conj (f i) (g i)) :=
  ((Fast.const [false,true,true]).append h.fast).append k.fast
theorem either (h : Works c f) (k : Works c g) : Works c (fun i => FormR.disj (f i) (g i)) :=
  ((Fast.const [true,false,false]).append h.fast).append k.fast
end Works

end OpenLoop.Timed
end
