import Target
import Mathlib

open Finset

/-- A packing that uses every vertex determines the triple containing each vertex. -/
lemma packing_onto {V : Type} [Fintype V] {k : ℕ} (p : Fin k × Fin 3 ↪ V)
    (h : Fintype.card V = 3*k) : Function.Surjective p := by
  apply ((Fintype.bijective_iff_injective_and_card p).mpr ⟨p.injective,?_⟩).2
  simp [h,Nat.mul_comm]

def pathUses (t : Fin 3 → Bool) : ℕ := (Finset.univ.filter (fun i => t i = true)).card

theorem pathUses_le (t : Fin 3 → Bool) : pathUses t ≤ 3 := by
  simpa [pathUses] using Finset.card_le_univ (Finset.univ.filter fun i => t i = true)

theorem mixed_path_load (t : Fin 3 → Bool) (h : pathUses t < 3) :
    pathUses t ≤ 2 * (3 - pathUses t) := by omega

theorem fibre_count {k : ℕ} {V : Type} [Fintype V] (e : (Fin k × Fin 3) ≃ V)
    (B : V → Bool) :
    (Finset.univ.filter (fun v => B v = true)).card =
      ∑ i : Fin k, pathUses (fun j => B (e (i,j))) := by
  classical
  let F := fun z : Fin k × Fin 3 => B (e z) = true
  have he : (Finset.univ.filter (fun v => B v = true)).card =
      (Finset.univ.filter F).card := by
    let eo : {v // B v = true} ≃ {z // F z} :=
      e.symm.subtypeEquiv (fun v => by simp [F])
    simpa only [Fintype.card_subtype] using Fintype.card_congr eo
  rw [he]
  simp only [pathUses,Finset.card_filter]
  rw [Fintype.sum_prod_type]

theorem residue_forces_two {k : ℕ} (f : Fin k → ℕ)
    (hres : (∑ i, f i) % 3 = 2) :
    2 ≤ ∑ i ∈ Finset.univ.filter (fun i => f i ≠ 3), f i := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => f i = 3) f
  have hfull : (∑ i ∈ Finset.univ.filter (fun i => f i = 3), f i) =
      (Finset.univ.filter (fun i => f i = 3)).card * 3 := by
    calc
      _ = ∑ _i ∈ Finset.univ.filter (fun i => f i = 3), (3 : ℕ) :=
        Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
      _ = _ := by simp
  rw [hfull] at hsplit
  rw [← hsplit,Nat.add_mod,Nat.mul_mod] at hres
  simp at hres
  change (∑ i ∈ Finset.univ.filter (fun i => f i ≠ 3), f i) % 3 = 2 at hres
  omega

/-- The total number of vertices drawn from the blocks by crossing triples is at least two per
block if each block has size two modulo three. The charge to the connector vertices is at most
two per connector. When the numbers of blocks and connectors agree, every mixed triple therefore
has exactly two vertices inside one block and one connector. -/
theorem blocks_use_connectors {k m : ℕ} (f : Fin m → Fin k → ℕ) (z : Fin k → ℕ)
    (hres : ∀ b, (∑ i, f b i) % 3 = 2)
    (hz : (∑ i, z i) = m)
    (hcap : ∀ i, (∑ b, if f b i = 3 then 0 else f b i) ≤ 2 * z i) :
    ∀ i, (∑ b, if f b i = 3 then 0 else f b i) = 2 * z i := by
  classical
  have hb (b : Fin m) : 2 ≤ ∑ i, if f b i = 3 then 0 else f b i := by
    have h := residue_forces_two (f b) (hres b)
    convert h using 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hh : f b i = 3 <;> simp [hh]
  have hl : m * 2 ≤ ∑ b : Fin m, ∑ i : Fin k, if f b i = 3 then 0 else f b i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun b _ => hb b)
  have hu : (∑ i : Fin k, ∑ b : Fin m, if f b i = 3 then 0 else f b i) ≤
      ∑ i, 2 * z i := Finset.sum_le_sum (fun i _ => hcap i)
  have hr : (∑ i, 2 * z i) = 2*m := by rw [← Finset.mul_sum,hz]
  rw [Finset.sum_comm] at hl
  intro i
  by_contra! hne
  have hlt := lt_of_le_of_ne (hcap i) hne
  have hs := Finset.sum_lt_sum (s := Finset.univ)
    (fun j _ => hcap j) ⟨i,Finset.mem_univ i,hlt⟩
  omega

abbrev Block := Fin 6
abbrev Connector := Fin 6
abbrev PackingPart := Block ⊕ Connector

/-- The global first connector meets only other connectors. All other edges
are within a block or have at least one connector endpoint. -/
def PackingShape (u v : PackingPart) : Prop :=
  match u,v with
  | .inl a,.inl b => a = b
  | .inr a,.inl _ => a ≠ 0
  | .inl _,.inr a => a ≠ 0
  | .inr _,.inr _ => True

instance (u v : PackingPart) : Decidable (PackingShape u v) := by
  cases u <;> cases v <;> unfold PackingShape <;> infer_instance

def connectorIndicator : PackingPart → Bool
  | .inl _ => false
  | .inr _ => true

def connectorLoad (t : Fin 3 → PackingPart) : ℕ := pathUses (fun i => connectorIndicator (t i))
def blockLoad (b : Block) (t : Fin 3 → PackingPart) : ℕ :=
  pathUses (fun i => decide (t i = Sum.inl b))

def partialLoad (t : Fin 3 → PackingPart) : ℕ :=
  ∑ b : Block, if blockLoad b t = 3 then 0 else blockLoad b t

theorem path_load_bound (t : Fin 3 → PackingPart) : PackingShape (t 0) (t 1) →
    PackingShape (t 1) (t 2) → partialLoad t ≤ 2 * connectorLoad t := by
  have h : ∀ a b c : PackingPart, PackingShape a b → PackingShape b c →
      partialLoad ![a,b,c] ≤ 2 * connectorLoad ![a,b,c] := by decide +kernel
  have ht : t = ![t 0,t 1,t 2] := by funext i; fin_cases i <;> rfl
  exact ht ▸ h (t 0) (t 1) (t 2)

theorem first_connector_strict (t : Fin 3 → PackingPart) : PackingShape (t 0) (t 1) →
    PackingShape (t 1) (t 2) → (∃ i, t i = .inr 0) →
    partialLoad t < 2 * connectorLoad t := by
  have h : ∀ a b c : PackingPart, PackingShape a b → PackingShape b c →
      (a = .inr 0 ∨ b = .inr 0 ∨ c = .inr 0) →
      partialLoad ![a,b,c] < 2 * connectorLoad ![a,b,c] := by decide +kernel
  intro ha hb
  rintro ⟨i,hi⟩
  have ht : t = ![t 0,t 1,t 2] := by funext i; fin_cases i <;> rfl
  have he : t 0 = .inr 0 ∨ t 1 = .inr 0 ∨ t 2 = .inr 0 := by
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  exact ht ▸ h (t 0) (t 1) (t 2) ha hb he

theorem noThreePathFactor {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hsize : Fintype.card V = 3*k) (part : V → PackingPart)
    (hshape : ∀ u v, G.Adj u v → PackingShape (part u) (part v))
    (hblocks : ∀ b : Block, (Finset.univ.filter (fun v => decide (part v = .inl b) = true)).card % 3 = 2)
    (hconnectors : (Finset.univ.filter (fun v => connectorIndicator (part v) = true)).card = 6)
    (hfirst : ∃ v, part v = .inr 0) :
    ¬ HasTriplePacking G k := by
  rintro ⟨p,hp⟩
  let ep : (Fin k × Fin 3) ≃ V := Equiv.ofBijective p ⟨p.injective,packing_onto p hsize⟩
  let t (i : Fin k) (j : Fin 3) : PackingPart := part (p (i,j))
  have hb (b : Block) : (∑ i, blockLoad b (t i)) % 3 = 2 := by
    change (∑ i, pathUses (fun j => decide (part (ep (i,j)) = Sum.inl b))) % 3 = 2
    rw [← fibre_count ep (fun v => decide (part v = .inl b))]
    exact hblocks b
  have hz : (∑ i, connectorLoad (t i)) = Fintype.card Block := by
    change (∑ i, pathUses (fun j => connectorIndicator (part (ep (i,j))))) = Fintype.card Block
    rw [← fibre_count ep (fun v => connectorIndicator (part v)), hconnectors,Fintype.card_fin]
  have hc (i : Fin k) : partialLoad (t i) ≤ 2 * connectorLoad (t i) :=
    path_load_bound (t i) (hshape _ _ (hp i).1) (hshape _ _ (hp i).2)
  have he := blocks_use_connectors (fun b i => blockLoad b (t i)) (fun i => connectorLoad (t i))
    hb hz hc
  obtain ⟨v,hv⟩ := hfirst
  obtain ⟨⟨i,j⟩,hij⟩ := packing_onto p hsize v
  have hh : t i j = .inr 0 := by change part (p (i,j)) = _; rw [hij,hv]
  exact (first_connector_strict (t i) (hshape _ _ (hp i).1) (hshape _ _ (hp i).2) ⟨j,hh⟩).ne (he i)
