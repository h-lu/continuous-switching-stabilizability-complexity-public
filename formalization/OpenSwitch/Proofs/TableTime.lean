module

public import OpenSwitch.Proofs.ReadLists

/-!
Bound encoded matrix tables, cap malformed dimensions and provide polynomial-time access to
entries.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OpenLoop.Timed


variable {ι κ α β γ : Type} [Glyph α] [Glyph β] [Glyph γ]
  {c : ι → Bits} {f g : ι → α} {u v : ι → ℕ} {b : ι → Bool}

variable {m d : ι → ℕ} {L : ∀ i, Table (m i) (d i)}

theorem flatten_bound {n k : ℕ} {f : Fin n → Bits} (h : ∀ i, k ≤ (f i).length) :
    n*k ≤ (List.ofFn f).flatten.length := by
  rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

theorem encode_bound {m d : ℕ} (L : Table m d) (hm : 0 < m) (hd : 0 < d) :
    m ≤ (encode L).length ∧ d ≤ (encode L).length := by
  have hh : m*(d*(d*1)) ≤ (List.ofFn fun i => rectCode (L i)).flatten.length := by
    refine flatten_bound fun i => flatten_bound fun j => flatten_bound fun k => ?_
    simp [ratCode,intCode]
  simp only [encode,List.length_append]
  have ha := Nat.le_mul_of_pos_right m (show 0 < d*(d*1) by positivity)
  have hb := Nat.le_mul_of_pos_left (d*(d*1)) hm
  have hc := Nat.le_mul_of_pos_right d hd
  rw [Nat.mul_one] at ha hb hh
  omega

def capped (w : Bits) : RawTable :=
  let a := readNat w
  let b := readNat a.2
  let n := min a.1 w.length
  let k := min b.1 w.length
  (n,k,(readMany (readRows k) n b.2).1)

theorem capped_encode {m d : ℕ} (L : Table m d) (hm : 0 < m) (hd : 0 < d) :
    capped (encode L) = rawTable L := by
  have h := parse_code L
  have hu : (readNat (encode L)).1 = m := congrArg Prod.fst h
  have hv : (readNat (readNat (encode L)).2).1 = d := congrArg (fun r => r.2.1) h
  obtain ⟨hn,hk⟩ := encode_bound L hm hd
  simp only [parse,capped,hu,hv,min_eq_left hn,min_eq_left hk] at h ⊢
  exact h

theorem Works.capped {l : ι → Bits} (h : Works c l) : Works c fun i => Timed.capped (l i) := by
  have hm := h.readBin.cap h.length
  have hd := h.afterFrame.readBin.cap h.length
  have hp := ((Reads.frac c).many hd).many hd
  exact hm.pair (hd.pair (hp.manyWorks hm h.afterFrame.afterFrame).fst)

def asTable (r : RawTable) : Table r.1 r.2.1 :=
  fun i => Matrix.of fun j k => entry (r.2.2.getD i.val []) j.val k.val

theorem asTable_raw {m d : ℕ} (L : Table m d) : asTable (rawTable L) = L := by
  funext i
  ext j k
  change entry ((List.ofFn fun a => rows (L a)).getD i.val []) j.val k.val = L i j k
  change Fin m at i
  change Fin d at j k
  rw [getD_ofFn,entry_rows]

def TableTime (c : ι → Bits) {m d : ι → ℕ} (L : ∀ i, Table (m i) (d i)) :=
  Works c fun i => rawTable (L i)

namespace TableTime
theorem raw (h : TableTime c L) : Works c fun i => rawTable (L i) := h
theorem modes (h : TableTime c L) : Works c m := h.raw.fst
theorem dim (h : TableTime c L) : Works c d := h.raw.snd.fst
theorem matrices (h : TableTime c L) : Works c fun i => List.ofFn fun j => rows (L i j) :=
  h.raw.snd.snd
theorem sub (h : TableTime c L) (r : κ → ι) :
    TableTime (fun k => c (r k)) (m := fun k => m (r k)) (d := fun k => d (r k))
      (fun k => L (r k)) := h.raw.sub r
theorem along (h : TableTime c L) (r : κ → ι) {e : κ → Bits} (hc : Fast e (fun k => c (r k))) :
    TableTime e (m := fun k => m (r k)) (d := fun k => d (r k)) (fun k => L (r k)) :=
  h.raw.along r hc
theorem cell (h : TableTime c L) {a : ∀ i, Fin (m i)} {b e : ∀ i, Fin (d i)}
    (ha : Works c fun i => (a i).val) (hb : Works c fun i => (b i).val)
    (he : Works c fun i => (e i).val) : Works c fun i => L i (a i) (b i) (e i) :=
  (((h.matrices.getD ha (Works.const [])).getD hb (Works.const [])).getD he
    (Works.const 0)).eq fun _ => by simp [rows]

theorem make (hm : Works c m) (hd : Works c d)
    (h : ∀ {κ : Type} {e : κ → Bits} (r : κ → ι)
      (x : ∀ i, Fin (m (r i))) (y z : ∀ i, Fin (d (r i))), Fast e (fun i => c (r i)) →
      Works e (fun i => (x i).val) → Works e (fun i => (y i).val) →
      Works e (fun i => (z i).val) → Works e (fun i => L (r i) (x i) (y i) (z i))) :
    TableTime c L := by
  refine hm.pair (hd.pair (hm.ofFn (w := fun i j => rows (L i j)) ?_))
  intro e he hx
  have hd₁ := hd.along Sigma.fst he
  refine hd₁.ofFn (w := fun i j => List.ofFn (L i.1 i.2 j)) ?_
  intro f hf hy
  have hd₂ := hd₁.along Sigma.fst hf
  refine hd₂.ofFn (w := fun i : Stage (fun a : Stage m => d a.1) => L i.1.1 i.1.2 i.2) ?_
  intro g hg hz
  have hg' := hg.trans (hf.sub Sigma.fst)
  exact h (e := g) (fun i => i.1.1.1) (fun i => i.1.1.2) (fun i => i.1.2) (fun i => i.2)
    (hg'.trans (he.sub (Sigma.fst ∘ Sigma.fst))) (hx.along (Sigma.fst ∘ Sigma.fst) hg') (hy.along Sigma.fst hg) hz

theorem encode (h : TableTime c L) : Works c fun i => OpenLoop.encode (L i) := by
  have hs {κ : Type} {e : κ → Bits} {w : κ → List ℚ} (hw : Works e w) :
      Works e fun i => putList OpenLoop.ratCode (w i) :=
    (hw.map (fun _ => OpenLoop.ratCode) fun _ _ h => h.ratCode).flatten
  have hy {κ : Type} {e : κ → Bits} {w : κ → Rows} (hw : Works e w) :
      Works e fun i => putList (putList OpenLoop.ratCode) (w i) :=
    (hw.map (fun _ => putList OpenLoop.ratCode) fun _ _ h => hs h).flatten
  exact ((h.modes.natCode.append h.dim.natCode).append
    (h.matrices.map (fun _ => putList (putList OpenLoop.ratCode))
      fun _ _ h => hy h).flatten).eq fun _ => put_raw _
end TableTime

theorem Works.asTable {r : ι → RawTable} (h : Works c r) :
    TableTime c (m := fun i => (r i).1) (d := fun i => (r i).2.1)
      (fun i => Timed.asTable (r i)) := by
  refine TableTime.make h.fst h.snd.fst ?_
  intro κ e f x y z he hx hy hz
  exact ((((h.snd.snd.along f he).getD hx (Works.const [])).getD hy (Works.const [])).getD hz
    (Works.const 0))

end OpenLoop.Timed
end
