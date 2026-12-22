import CountObstruction

open SimpleGraph Finset

/-- Each block has a spanning cycle and all opposite-pair edges except the pair of ports. -/
abbrev BlockVertex (m : ℕ) := Fin (2*m+2)

def portA {m : ℕ} : BlockVertex m := 0
def portB (m : ℕ) : BlockVertex m := ⟨m+1,by omega⟩
def opposite {m : ℕ} (u : BlockVertex m) : BlockVertex m := u + portB m

def blockGraph (m : ℕ) : SimpleGraph (BlockVertex m) :=
  cycleGraph (2*m+2) ⊔ fromRel (fun u v => v = opposite u ∧ u ≠ portA ∧ u ≠ portB m)

theorem opposite_involutive {m : ℕ} : Function.Involutive (@opposite m) := by
  intro u
  apply Fin.ext
  change (((u.val+(m+1))%(2*m+2))+(m+1))%(2*m+2) = u.val
  rw [Nat.mod_add_mod]
  have he : u.val+(m+1)+(m+1) = u.val+(2*m+2) := by omega
  rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt u.isLt]

theorem opposite_portA (m : ℕ) : opposite (portA : BlockVertex m) = portB m := by
  unfold opposite
  exact zero_add _

theorem opposite_portB (m : ℕ) : opposite (portB m) = portA := by
  rw [← opposite_portA m,opposite_involutive]

theorem opposite_ne_self {m : ℕ} (u : BlockVertex m) : opposite u ≠ u := by
  intro h
  have he : (u.val+(m+1))%(2*m+2) = u.val := congrArg Fin.val h
  by_cases hlt : u.val+(m+1)<2*m+2
  · rw [Nat.mod_eq_of_lt hlt] at he
    omega
  · have he' : u.val+(m+1) = (u.val+(m+1)-(2*m+2))+(2*m+2) := by omega
    rw [he',Nat.add_mod_right] at he
    have hu := u.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega

theorem block_graph_adj {m : ℕ} (u v : BlockVertex m) :
    (blockGraph m).Adj u v ↔ (cycleGraph (2*m+2)).Adj u v ∨
      (v = opposite u ∧ u ≠ portA ∧ u ≠ portB m) := by
  change (cycleGraph (2*m+2)).Adj u v ∨
    (fromRel (fun u v => v = opposite u ∧ u ≠ portA ∧ u ≠ portB m)).Adj u v ↔ _
  rw [fromRel_adj]
  constructor
  · rintro (hc|⟨_,he|he⟩)
    · exact Or.inl hc
    · exact Or.inr he
    · obtain ⟨hu,h0,h1⟩ := he
      have hv : v = opposite u := by rw [hu,opposite_involutive]
      refine Or.inr ⟨hv,?_,?_⟩
      · intro hu'
        rw [hu',opposite_portA] at hv
        exact h1 hv
      · intro hu'
        rw [hu',opposite_portB] at hv
        exact h0 hv
  · rintro (hc|⟨hv,h0,h1⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨fun he => opposite_ne_self u (hv.symm.trans he.symm),Or.inl ⟨hv,h0,h1⟩⟩
