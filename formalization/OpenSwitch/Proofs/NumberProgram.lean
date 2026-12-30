module

public import OpenSwitch.Proofs.NumberMacros
/-! The reversed integer program and its designated inputs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace OpenLoop

variable {m d n : ℕ}

namespace Number
open GraphCode GraphCode.Code Relation



open Counter (Store)
variable {k : ℕ} (M : Machine k)

abbrev Ix (k : ℕ) := Fin k × Bool

def choice (i : Ix k) : Fin k × Routine :=
  match M.code i.1 with
  | .inc r p => (p,inc r)
  | .test r p z => if i.2 then (p,checkZero r) else (z,dec r)
  | .stop => (i.1,select (I := Empty) fun _ => .skip)

def flowchart : Routine := net M.initial M.accept Prod.fst (fun i => (choice M i).1)
  (fun i => (choice M i).2)

def act (i : Ix k) := Run forward (choice M i).2
def target (i : Ix k) := (choice M i).1

theorem act_out (i : Ix k) (v : Store) (j n : ℕ)
    (h : act M i (encodeState v j) n) : ∃ w, machineStep M (i.1,v) (target M i,w) ∧
      n = encodeState w (j+1) := by
  unfold act choice at h
  unfold machineStep target choice
  cases he : M.code i.1 with
  | inc r p =>
    rw [he] at h
    exact ⟨_,rfl,(run_inc _ _ _).mp h⟩
  | test r p z =>
    rw [he] at h
    cases hb : i.2
    · rw [hb] at h
      obtain ⟨hr,hn⟩ := (run_dec r v j).mp h
      exact ⟨_,by simp [hr],hn⟩
    · rw [hb] at h
      obtain ⟨hr,hn⟩ := (run_check r v j).mp h
      exact ⟨_,by simp [hr],hn⟩
  | stop =>
    rw [he] at h
    obtain ⟨i,_⟩ := run_select.mp h
    exact i.elim

theorem act_in (a b : Fin k × Store) (j : ℕ) (h : machineStep M a b) :
    Edge Prod.fst (target M) (act M) (a.1,encodeState a.2 j) (b.1,encodeState b.2 (j+1)) := by
  unfold machineStep at h
  cases he : M.code a.1 with
  | inc r p =>
    rw [he] at h
    subst b
    exact ⟨(a.1,false),rfl,by simp [target,choice,he],by
      simp only [act,choice,he,run_inc]⟩
  | test r p z =>
    simp only [he] at h
    split at h
    · rename_i hv
      subst b
      exact ⟨(a.1,true),rfl,by simp [target,choice,he],by simp [act,choice,he,run_check,hv]⟩
    · rename_i hv
      subst b
      exact ⟨(a.1,false),rfl,by simp [target,choice,he],by simp [act,choice,he,run_dec,hv]⟩
  | stop => rw [he] at h; contradiction

theorem encode_start (ρ : ℕ) : encodeState ![ρ,0] 0 = targetNumber ρ := by
  simp [encodeState,load,val,targetNumber]

theorem simulation (ρ : ℕ) (q : Fin k × Store)
    (h : ReflTransGen (machineStep M) (M.initial,![ρ,0]) q) :
    ∃ j, Path Prod.fst (target M) (act M) M.initial q.1 (targetNumber ρ) (encodeState q.2 j) := by
  induction h with
  | refl => exact ⟨0,by rw [encode_start]; exact .refl⟩
  | tail _ hb ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨j+1,ReflTransGen.tail hj (act_in M _ _ _ hb)⟩

theorem decode (ρ n : ℕ) (h : Run forward (flowchart M) (targetNumber ρ) n) :
    Accepts M ρ := by
  have he : Path Prod.fst (target M) (act M) M.initial M.accept (targetNumber ρ) n := h
  have hs := he.inv (J := fun q m => ∃ v j, ReflTransGen (machineStep M)
      (M.initial,![ρ,0]) (q,v) ∧ m = encodeState v j)
    ⟨_,0,.refl,(encode_start _).symm⟩ (by
      rintro i x y ⟨v,j,hv,rfl⟩ hi
      obtain ⟨w,hw,hy⟩ := act_out M i _ _ _ hi
      exact ⟨w,j+1,hv.tail hw,hy⟩)
  obtain ⟨v,_,hv,_⟩ := hs
  exact ⟨v,hv⟩

def guess : Routine := star (atom .inc)

theorem guess_any (a n : ℕ) : Run numberMove guess a (a+n) := by
  rw [guess,run_star]
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail rfl

def source := guess * (flowchart M).reverse

theorem run_source (ρ : ℕ) :
    Run numberMove (source M) 1 (targetNumber ρ) ↔ Accepts M ρ := by
  rw [source,run_mul]
  constructor
  · rintro ⟨n,_,h⟩
    exact decode M _ n ((run_reverse _).mp h)
  · rintro ⟨v,h⟩
    obtain ⟨j,hj⟩ := simulation M ρ _ h
    refine ⟨_,?_,(run_reverse _).mpr hj⟩
    have hh := large v j
    simpa [Nat.add_sub_of_le (show 1 ≤ encodeState v j by omega)] using
      guess_any 1 (encodeState v j - 1)

theorem target_ge (ρ : ℕ) : 2 ≤ targetNumber ρ := by
  have hh := large ![ρ,0] 0
  rw [encode_start] at hh
  omega

theorem number_program :
    ∃ (h : ℕ) (I : Program h NumberOp), NoExit I ∧ ∀ ρ, Accepts M ρ ↔
      Reaches I numberMove 1 I.terminal (targetNumber ρ) := by
  obtain ⟨h,I,hn,_,hs,hc,_⟩ := GraphCode.compile (source M) numberMove (all_true _)
  exact ⟨h,I,hn,fun ρ => (run_source M ρ).symm.trans
    ⟨hc _ _ (by have := target_ge ρ; omega),hs _ _⟩⟩

end Number
end OpenLoop
end
