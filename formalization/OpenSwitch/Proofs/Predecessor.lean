module

public import OpenSwitch.Proofs.Storage

/-!
Identify the action from the preceding vertex and recover the required centered layout.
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

theorem as_inj : Function.Injective (@asReal d) := by
  intro x y h
  ext i; exact Rat.cast_injective (congrFun h i : (x i:ℝ) = (y i:ℝ))

theorem as_pack (t : ℚ) (x : QVec 2) :
    asReal (pack t x) = pack (t : ℝ) (asReal x) := by
  ext i; fin_cases i <;> rfl

theorem as_smul (a : ℚ) (x : QVec d) :
    asReal (a • x) = (a:ℝ) • asReal x := by ext; simp [asReal]

theorem as_add (x y : QVec d) :
    asReal (x+y) = asReal x+asReal y := by ext; simp [asReal]

theorem as_pair (x y : QVec 2) :
    (pairQ x y : ℝ) = asReal x 0*asReal y 0 + asReal x 1*asReal y 1 := by
  simp [asReal,pairQ,Fin.sum_univ_two]

theorem boost_from_offset (v x : Vec 2) (t a μ θ γ : ℝ) (hg : 0 < γ) :
    pack t ((a • (1 : Mat 2) + (μ-a) • outer v v).mulVec x) +
      t • Fin.cons (a*Real.cosh θ-1) ((a*Real.sinh θ) • v) +
      ((γ • v) 0*x 0+(γ • v) 1*x 1) •
      γ⁻¹ • Fin.cons (a*Real.sinh θ) ((a*Real.cosh θ-μ) • v) =
        (a • boost v θ).mulVec (pack t x) := by
  rw [Matrix.smul_mulVec,boost_vec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec]
  ext i; fin_cases i <;>
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    simp [pack,dot,outer,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> field_simp <;> ring

theorem predecessor (ha : FixedData A P) {ε : ℚ} (hε : 0 < ε)
    (he : NextVertex j (P.vertex s)) :
    (circuit P ε).V s*(circuit P ε).U j = operation P s := by
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : QVec 3) = X
  obtain ⟨v,θ,γ,hd⟩ := details ha he
  apply as_inj
  rw [← pack_eta X,before_eval ha hε he]
  dsimp only [operation,factor,deep,tang]
  rw [next_prev he,as_add,as_add,as_smul,as_smul,as_pack,← real_mulVec,← real_mulVec,
    as_pack,as_pair,realMat_smul,hd.mat,hd.axes,hd.direction,hd.along_eq,hd.inward_eq]
  exact boost_from_offset _ _ _ _ _ _ _ hd.scale

theorem realizes (ha : FixedData A P) {ε : ℚ} (hε : 0 < ε) :
    Realizes P ε (circuit P ε) := by
  have hs := ha.2.2.2.1
  exact ⟨hε,rfl,rfl,rfl,rfl,fixed_incidence hs rfl rfl rfl,
    ⟨layout P ε,rfl,rfl,rfl,rfl,rfl,offset_zero hs ε,fun _ _ => offset_step ha ε,
      prescribed ha hε,layout_maps _ _⟩,
    fun s => ⟨stay ha ε s,projection (stay ha ε s),fun _ => predecessor ha hε⟩⟩

def Centered (P : Preset m n h) : Prop := ∀ i, P.p (opp i) = -P.p i

theorem setup_centered (b : Fin m → LetterBlock) (G : ℕ) (E : ℚ) :
    Centered (setup b G E) := fun i => point_opp (by rw [List.length_append,← two_mul]; exact dvd_mul_right 2 _) i

theorem has_layout (ha : FixedData A P) (hc : Centered P) {ε : ℚ} (hε : 0 < ε) :
    HasLayout (circuit P ε) := by
  obtain ⟨hi,⟨_,ho⟩,_,hp⟩ := ha.2.2.2.2.1
  refine ⟨layout P ε,layout_maps _ _,⟨hε,offset_zero ha.2.2.2.1 ε,hi,frame_diag ha,
    ?_,?_⟩,?_⟩
  · intro i j he
    exact ⟨(congrArg P.p (Fin.ext he : j = opp i)).trans (hc i),(ho i j he).2⟩
  · intro i j he
    exact ⟨(hp i j he).1,offset_step ha ε he,(hp i j he).2⟩
  · intro s j he
    obtain ⟨v,θ,γ,hv,ht,hg,hb,hm,h1,h2,h3,h4,h5,h6⟩ := prescribed ha hε s j he
    refine ⟨_,_,_,_,_,hb,ht,hg,hv,h1,h2,h3,h4,?_,h5,h6⟩
    rw [predecessor ha hε he,operation,realMat_smul,hm]

end PolyCircuit
end OpenLoop
end
