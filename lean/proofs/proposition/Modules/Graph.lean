import Blocks

open SimpleGraph Finset

abbrev PackingVertex (m : ℕ) := (Block × BlockVertex m) ⊕ Connector

def centralPort (b : Block) : Connector := if b.val < 3 then 1 else 2
def outerPort (b : Block) : Connector := ⟨3+b.val%3,by omega⟩

def directLink (a b : Connector) : Prop :=
  (a = 0 ∧ 3 ≤ b.val) ∨ (b = 0 ∧ 3 ≤ a.val)

instance (a b : Connector) : Decidable (directLink a b) := by unfold directLink; infer_instance

def connectorLink {m : ℕ} (b : Block) (v : BlockVertex m) (c : Connector) : Prop :=
  (v = portA ∧ c = centralPort b) ∨ (v = portB m ∧ c = outerPort b)

instance {m : ℕ} (b : Block) (v : BlockVertex m) (c : Connector) :
    Decidable (connectorLink b v c) := by unfold connectorLink; infer_instance

def packingAdj {m : ℕ} : PackingVertex m → PackingVertex m → Prop
  | .inl (b,u),.inl (c,v) => b = c ∧ (blockGraph m).Adj u v
  | .inl (b,u),.inr c => connectorLink b u c
  | .inr c,.inl (b,u) => connectorLink b u c
  | .inr a,.inr b => directLink a b

def packingGraph (m : ℕ) : SimpleGraph (PackingVertex m) where
  Adj := packingAdj
  symm := ⟨by
    intro a b h
    rcases a with ⟨a,u⟩|a <;> rcases b with ⟨b,v⟩|b
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (⟨b,u⟩|a) h
    · exact (blockGraph m).loopless.irrefl u h.2
    · have : ¬directLink a a := by fin_cases a <;> decide
      exact this h⟩

instance (m : ℕ) : DecidableRel (packingGraph m).Adj := by
  intro a b
  rcases a with ⟨a,u⟩|a <;> rcases b with ⟨b,v⟩|b
  · change Decidable (a = b ∧ (blockGraph m).Adj u v)
    unfold blockGraph
    infer_instance
  · exact inferInstanceAs (Decidable (connectorLink a u b))
  · exact inferInstanceAs (Decidable (connectorLink b v a))
  · exact inferInstanceAs (Decidable (directLink a b))

def packingPart {m : ℕ} : PackingVertex m → PackingPart
  | .inl (b,_) => .inl b
  | .inr c => .inr c

theorem centralPort_ne_zero (b : Block) : centralPort b ≠ 0 := by fin_cases b <;> decide
theorem outerPort_ne_zero (b : Block) : outerPort b ≠ 0 := by fin_cases b <;> decide

theorem packingGraph_shape {m : ℕ} (u v : PackingVertex m) :
    (packingGraph m).Adj u v → PackingShape (packingPart u) (packingPart v) := by
  intro h
  rcases u with ⟨u,a⟩|u <;> rcases v with ⟨v,b⟩|v
  · exact h.1
  · change connectorLink u a v at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact centralPort_ne_zero u
    · exact outerPort_ne_zero u
  · change connectorLink v b u at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact centralPort_ne_zero v
    · exact outerPort_ne_zero v
  · trivial

theorem packingGraph_nopacking (m : ℕ) (hm : m % 3 = 0) :
    ¬ HasTriplePacking (packingGraph m) (4*m+6) := by
  apply noThreePathFactor (part := packingPart)
  · simp [Fintype.card_sum,Fintype.card_prod]
    omega
  · exact packingGraph_shape
  · intro b
    have hc : (Finset.univ.filter (fun v : PackingVertex m => decide (packingPart v = .inl b) = true)).card =
        Fintype.card (BlockVertex m) := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_congr
      refine Equiv.ofBijective (fun i => ?_) ?_
      · rcases i with ⟨⟨c,v⟩|c,h⟩
        · exact v
        · simp [packingPart] at h
      · constructor
        · rintro ⟨⟨a,u⟩|a,ha⟩ ⟨⟨c,v⟩|c,hc⟩ h
          · have hab : a = b := by simpa [packingPart] using ha
            have hcb : c = b := by simpa [packingPart] using hc
            subst a
            subst c
            exact Subtype.ext (congrArg (fun x => Sum.inl (b,x)) h)
          all_goals simp [packingPart] at ha hc
        · intro v
          exact ⟨⟨.inl (b,v),by simp [packingPart]⟩,rfl⟩
    rw [hc,Fintype.card_fin]
    omega
  · have hc : (Finset.univ.filter (fun v : PackingVertex m =>
        connectorIndicator (packingPart v) = true)).card = Fintype.card Connector := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_congr
      let e : Connector ≃ {v : PackingVertex m // connectorIndicator (packingPart v) = true} :=
        Equiv.ofBijective (fun i => ⟨.inr i,rfl⟩) (by
          constructor
          · intro a b h
            exact Sum.inr.inj (congrArg Subtype.val h)
          · rintro ⟨⟨a,u⟩|a,ha⟩
            · cases ha
            · exact ⟨a,rfl⟩)
      exact e.symm
    simp [hc]
  · exact ⟨.inr 0,rfl⟩
