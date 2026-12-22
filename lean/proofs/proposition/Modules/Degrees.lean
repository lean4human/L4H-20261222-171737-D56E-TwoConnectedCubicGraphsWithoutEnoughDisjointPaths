import Graph

open Finset SimpleGraph

theorem opposite_ne_cycle_neighbor {m : ℕ} (hm : 1 ≤ m) (u : BlockVertex m) :
    ¬ (cycleGraph (2*m+2)).Adj u (opposite u) := by
  rw [cycleGraph_adj]
  unfold opposite
  rw [add_sub_cancel_left,sub_add_eq_sub_sub,sub_self,zero_sub]
  have hp : (portB m : BlockVertex m) ≠ 1 := by
    intro h
    have he := congrArg Fin.val h
    change m+1 = 1%(2*m+2) at he
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hself : -(portB m : BlockVertex m) = portB m := by
    have e := opposite_portB m
    unfold opposite at e
    have e' : portB m + portB m = (0 : BlockVertex m) := e
    exact (neg_eq_iff_add_eq_zero.mpr e')
  rw [hself]
  exact fun h => hp (by rcases h with h|h <;> exact h)

theorem cycle_neighbor_distinct {m : ℕ} (hm : 1 ≤ m) (u : BlockVertex m) :
    u - 1 ≠ u + 1 := by
  intro h
  have h' : (-1 : BlockVertex m) = 1 := add_left_cancel (by simpa only [sub_eq_add_neg] using h)
  have hh : (1 : BlockVertex m) + 1 = 0 := by
    calc
      _ = (1 : BlockVertex m) + (-1) := by rw [h']
      _ = _ := add_neg_cancel _
  have hv := congrArg Fin.val hh
  change ((1%(2*m+2))+(1%(2*m+2)))%(2*m+2)=0 at hv
  rw [Nat.mod_eq_of_lt (show 1<2*m+2 by omega)] at hv
  rw [Nat.mod_eq_of_lt (show 1+1<2*m+2 by omega)] at hv
  omega

def blockNeighborSet {m : ℕ} (b : Block) (u : BlockVertex m) : Finset (PackingVertex m) :=
  {Sum.inl (b,u-1),Sum.inl (b,u+1),
    if u = portA then Sum.inr (centralPort b) else
      if u = portB m then Sum.inr (outerPort b) else Sum.inl (b,opposite u)}

theorem portA_ne_portB (m : ℕ) : (portA : BlockVertex m) ≠ portB m := by
  intro h
  have he := congrArg Fin.val h
  change 0 = m+1 at he
  omega

theorem packed_block_degree {m : ℕ} (hm : 1 ≤ m) (b : Block) (u : BlockVertex m) :
    (packingGraph m).degree (Sum.inl (b,u)) = 3 := by
  change ((packingGraph m).neighborFinset (Sum.inl (b,u))).card = 3
  have he : (packingGraph m).neighborFinset (Sum.inl (b,u)) = blockNeighborSet b u := by
    ext v
    rw [mem_neighborFinset]
    rcases v with ⟨d,v⟩|d
    · change (b=d ∧ (blockGraph m).Adj u v) ↔ _
      rw [block_graph_adj]
      have hcycle : (cycleGraph (2*m+2)).Adj u v ↔ v=u-1 ∨ v=u+1 := by
        rw [← mem_neighborFinset,cycleGraph_neighborFinset]
        simp
      rw [hcycle]
      unfold blockNeighborSet
      by_cases h0 : u = portA
      · simp [h0,eq_comm]
        tauto
      by_cases h1 : u = portB m
      · simp [h1,portA_ne_portB,eq_comm]
        tauto
      simp [h0,h1,eq_comm]
      tauto
    · change connectorLink b u d ↔ _
      unfold connectorLink blockNeighborSet
      by_cases h0 : u = portA
      · simp [h0,portA_ne_portB,eq_comm]
      by_cases h1 : u = portB m
      · simp [h1,portA_ne_portB,eq_comm]
      · simp [h0,h1]
  rw [he]
  have hne : (Sum.inl (b,u-1) : PackingVertex m) ≠ Sum.inl (b,u+1) :=
    fun h => cycle_neighbor_distinct hm u (congrArg Prod.snd (Sum.inl.inj h))
  have hmem₀ : (cycleGraph (2*m+2)).Adj u (u-1) := by
    rw [←mem_neighborFinset,cycleGraph_neighborFinset]
    simp
  have hmem₁ : (cycleGraph (2*m+2)).Adj u (u+1) := by
    rw [←mem_neighborFinset,cycleGraph_neighborFinset]
    simp
  have hno := opposite_ne_cycle_neighbor hm u
  have hx : u-1 ≠ opposite u := fun h => hno (h ▸ hmem₀)
  have hy : u+1 ≠ opposite u := fun h => hno (h ▸ hmem₁)
  unfold blockNeighborSet
  split <;> try split
  all_goals simp [card_insert_of_notMem, hne, hx, hy]

def connectorNeighbors {m : ℕ} : Connector → Finset (PackingVertex m)
  | 0 => {.inr 3,.inr 4,.inr 5}
  | 1 => {.inl (0,portA),.inl (1,portA),.inl (2,portA)}
  | 2 => {.inl (3,portA),.inl (4,portA),.inl (5,portA)}
  | 3 => {.inr 0,.inl (0,portB m),.inl (3,portB m)}
  | 4 => {.inr 0,.inl (1,portB m),.inl (4,portB m)}
  | 5 => {.inr 0,.inl (2,portB m),.inl (5,portB m)}

theorem packed_connector_degree (m : ℕ) (c : Connector) :
    (packingGraph m).degree (Sum.inr c) = 3 := by
  change ((packingGraph m).neighborFinset (Sum.inr c)).card = 3
  have h : (packingGraph m).neighborFinset (Sum.inr c) = connectorNeighbors c := by
    ext v
    rw [mem_neighborFinset]
    rcases v with ⟨b,v⟩|d
    · change connectorLink b v c ↔ _
      fin_cases b <;> fin_cases c <;> simp [connectorLink,connectorNeighbors,centralPort,outerPort]
    · change directLink c d ↔ _
      fin_cases c <;> fin_cases d <;>
        simp [directLink,connectorNeighbors]
  rw [h]
  fin_cases c <;> simp [connectorNeighbors]

theorem packingGraph_cubic (m : ℕ) (hm : 1 ≤ m) : (packingGraph m).IsRegularOfDegree 3 := by
  rintro (⟨b,u⟩|c)
  · exact packed_block_degree hm b u
  · exact packed_connector_degree m c
