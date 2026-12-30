module

public import OpenSwitch.Proofs.Tours

/-!
Relate slot sequences to paths through a list of edges, respecting optional choices.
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

def allow (e : EdgeSpec m) (b : Bool) := b=false ∨ e.secondOp.isSome=true
def action (e : EdgeSpec m) (b : Bool) : RatMat 3 :=
  e.a • (if b then (e.secondOp.map Prod.snd).getD e.firstOp else e.firstOp)

def PlaysEdges : List (EdgeSpec m) → List (Fin m) → RatMat 3 → Prop
  | [],p,T => p=[] ∧ T=1
  | e::l,p,T => ∃ b q U, allow e b ∧ PlaysEdges l q U ∧
      p=(signpost e b).toList ++ q ∧ T=U*action e b

variable {l l' : List (EdgeSpec m)} {p p' : List (Fin m)} {T T' : RatMat 3} {e : EdgeSpec m}

theorem PlaysEdges.append (h : PlaysEdges l p T) (h' : PlaysEdges l' p' T') :
    PlaysEdges (l++l') (p++p') (T'*T) := by
  induction l generalizing p T with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    simpa
  | cons e l ih =>
    rw [PlaysEdges] at h
    obtain ⟨b,q,U,hb,hq,rfl,rfl⟩ := h
    exact ⟨b,_,_,hb,ih hq,List.append_assoc _ _ _,(mul_assoc _ _ _).symm⟩

theorem plays_append : PlaysEdges (l++l') p T ↔
    ∃ p₁ p₂ T₁ T₂, PlaysEdges l p₁ T₁ ∧ PlaysEdges l' p₂ T₂ ∧ p=p₁++p₂ ∧ T=T₂*T₁ := by
  refine ⟨?_,by rintro ⟨_,_,_,_,h,h',rfl,rfl⟩; exact h.append h'⟩
  induction l generalizing p T with
  | nil =>
    intro h
    exact ⟨[],p,1,T,⟨rfl,rfl⟩,h,rfl,(mul_one _).symm⟩
  | cons e l ih =>
    rw [List.cons_append,PlaysEdges]
    rintro ⟨b,q,U,hb,hq,rfl,rfl⟩
    obtain ⟨u,v,X,Y,hx,hy,rfl,rfl⟩ := ih hq
    exact ⟨_,_,_,_,⟨b,_,_,hb,hx,rfl,rfl⟩,hy,(List.append_assoc _ _ _).symm,mul_assoc _ _ _⟩

theorem plays_single : PlaysEdges [e] p T ↔
    ∃ b, allow e b ∧ p=(signpost e b).toList ∧ T=action e b := by
  simp [PlaysEdges]
  
theorem run_slots (hs : FixedSlots P) (w : List (Fin h)) :
    PlaysEdges ((w.map P.vertex).map P.edge) (labels P w) (discrete (operation P) w) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons s w ih =>
    rw [List.map_cons,List.map_cons,disc_cons,PlaysEdges]
    refine ⟨P.alt s,_,_,hs.2.2.2.2.2.1 s,ih,?_,rfl⟩
    rw [labels,List.filterMap_cons]
    change _ = (tag P s).toList ++ _
    cases tag P s <;> rfl

theorem slots_run (hs : FixedSlots P) (v : List (Fin n)) (h₁ : PlaysEdges (v.map P.edge) p T) :
    ∃ w, w.map P.vertex = v ∧ labels P w = p ∧ discrete (operation P) w = T := by
  induction v generalizing p T with
  | nil =>
    rw [List.map_nil,PlaysEdges] at h₁
    exact ⟨[],rfl,h₁.1.symm,h₁.2.symm⟩
  | cons i v ih =>
    rw [List.map_cons,PlaysEdges] at h₁
    obtain ⟨b,q,U,hb,hq,rfl,rfl⟩ := h₁
    obtain ⟨s,⟨hi,ha⟩,_⟩ := hs.2.2.2.2.2.2 _ _ hb
    obtain ⟨w,hv,hw,hu⟩ := ih hq
    refine ⟨s::w,by simp [hv,hi],?_,?_⟩
    · rw [labels,List.filterMap_cons,tag,hi,ha,← hw]
      cases signpost (P.edge i) b <;> rfl
    · rw [disc_cons,hu,operation,factor,slotBoost,hi,ha]; rfl

theorem common_run (r : List (RatMat 3)) :
    PlaysEdges (r.map (commonEdge m)) p T ↔ p=[] ∧ T=r.reverse.prod := by
  induction r generalizing p T with
  | nil => rfl
  | cons H r ih =>
    rw [List.map_cons,PlaysEdges,List.reverse_cons,List.prod_append,List.prod_singleton]
    simp [ih,allow,commonEdge,signpost,action]

end PolyCircuit
end OpenLoop
end
