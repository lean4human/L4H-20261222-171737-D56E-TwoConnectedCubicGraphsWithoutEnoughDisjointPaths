import Connectivity

open Finset SimpleGraph

theorem fin_packing_construction (N : ℕ) :
    ∃ (n k : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N < n ∧ 2 < n ∧
      (∀ S : Finset (Fin n), S.card < 2 → (G.induce ((S : Set (Fin n))ᶜ)).Connected) ∧
      G.IsRegularOfDegree 3 ∧ 3*k ≤ n ∧ ¬ HasTriplePacking G k := by
  let m := 3*(N+1)
  let n := 6*(2*m+2)+6
  let k := 4*m+6
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmk : m%3=0 := by dsimp [m]; omega
  have he : Fintype.card (PackingVertex m) = n := by simp [n]
  let e := Fintype.equivFinOfCardEq he
  let G := (packingGraph m).comap e.symm
  let d : DecidableRel G.Adj := Classical.decRel _
  let φ : G ≃g packingGraph m := ⟨e.symm,Iff.rfl⟩
  refine ⟨n,k,G,d,by dsimp [n,m]; omega,by dsimp [n]; omega,?_,?_,by dsimp [n,k]; omega,?_⟩
  · intro S hS
    let T := S.map e.symm.toEmbedding
    have ht : T.card < 2 := by simpa [T] using hS
    have hmem (a : Fin n) : e.symm a ∈ T ↔ a ∈ S := by
      constructor
      · intro ha
        obtain ⟨x,hx,he⟩ := mem_map.mp ha
        have hh : x=a := e.symm.injective he
        exact hh ▸ hx
      · exact fun h => mem_map.mpr ⟨a,h,rfl⟩
    have hb : Set.BijOn φ ((S : Set (Fin n))ᶜ) ((T : Set (PackingVertex m))ᶜ) := by
      refine ⟨?_,φ.injective.injOn,?_⟩
      · intro a ha
        exact fun hb => ha ((hmem a).mp hb)
      · intro a ha
        refine ⟨e a,?_,e.symm_apply_apply a⟩
        intro hb
        exact ha (by simpa using (hmem (e a)).mpr hb)
    exact (φ.induce hb).connected_iff.mpr (packingGraph_delete m hm T ht)
  · intro v
    rw [← φ.degree_eq v]
    exact packingGraph_cubic m hm (φ v)
  · rintro ⟨p,hp⟩
    apply packingGraph_nopacking m hmk
    exact ⟨p.trans e.symm.toEmbedding,fun i => ⟨(φ.map_adj_iff).mpr (hp i).1,
      (φ.map_adj_iff).mpr (hp i).2⟩⟩
