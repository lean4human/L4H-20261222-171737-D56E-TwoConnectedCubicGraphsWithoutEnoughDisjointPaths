import Skeleton
import Degrees

open Finset SimpleGraph

def deletionKind {m : ℕ} (g : Option (PackingVertex m)) : Cut :=
  g.bind fun
    | .inr c => some (.inr c)
    | .inl (b,u) => if u = portA then some (.inl (b,false)) else
      if u = portB m then some (.inl (b,true)) else none

theorem deletionKind_connector {m : ℕ} (g : Option (PackingVertex m)) (c : Connector) :
    cutConnector (deletionKind g) c ↔ g = some (.inr c) := by
  rcases g with _|g
  · simp [deletionKind,cutConnector]
  rcases g with ⟨b,u⟩|d
  · by_cases hA : u = portA
    · simp [deletionKind,cutConnector,hA]
    · by_cases hB : u = portB m
      · simp [deletionKind,cutConnector,(portA_ne_portB m).symm,hB]
      · simp [deletionKind,cutConnector,hA,hB]
  · simp [deletionKind,cutConnector]

theorem cut_kind_central {m : ℕ} (g : Option (PackingVertex m)) (b : Block)
    (h : ¬cutBlockPort (deletionKind g) b false) : g ≠ some (.inl (b,portA)) := by
  rintro rfl
  exact h (by simp [deletionKind,cutBlockPort])

theorem cut_kind_outer {m : ℕ} (g : Option (PackingVertex m)) (b : Block)
    (h : ¬cutBlockPort (deletionKind g) b true) : g ≠ some (.inl (b,portB m)) := by
  rintro rfl
  exact h (by simp [deletionKind,cutBlockPort,(portA_ne_portB m).symm])

theorem surviving_block_reachable {m : ℕ} (hm : 1 ≤ m) (g : Option (PackingVertex m))
    (b : Block) (a c : BlockVertex m)
    (ha : g ≠ some (.inl (b,a))) (hc : g ≠ some (.inl (b,c))) :
    ((packingGraph m).induce {v | g ≠ some v}).Reachable
      ⟨.inl (b,a),ha⟩ ⟨.inl (b,c),hc⟩ := by
  by_cases h : ∃ v : BlockVertex m, g = some (.inl (b,v))
  · obtain ⟨v,rfl⟩ := h
    let f : ((cycleGraph (2*m+2)).induce {u | u ≠ v}) →g
        (packingGraph m).induce {u | (some (.inl (b,v))) ≠ some u} :=
      ⟨fun u => ⟨.inl (b,u.val),fun he => u.property
          (congrArg Prod.snd (Sum.inl.inj (Option.some.inj he))).symm⟩,
       fun h => ⟨rfl,Or.inl h⟩⟩
    have ha' : a ≠ v := by intro he; subst a; exact ha rfl
    have hc' : c ≠ v := by intro he; subst c; exact hc rfl
    exact Reachable.map f (cycle_afterCut_preconnected (2*m+1) (by omega) v ⟨a,ha'⟩ ⟨c,hc'⟩)
  · let f : cycleGraph (2*m+2) →g (packingGraph m).induce {v | g ≠ some v} :=
      ⟨fun u => ⟨.inl (b,u),fun he => h ⟨u,he⟩⟩,
        fun h => ⟨rfl,Or.inl h⟩⟩
    exact Reachable.map f (preconnected_cycleGraph a c)

theorem packingGraph_delete_option (m : ℕ) (hm : 1 ≤ m) (g : Option (PackingVertex m)) :
    ((packingGraph m).induce {v | g ≠ some v}).Connected := by
  let cut := deletionKind g
  let part (v : {v : PackingVertex m // g ≠ some v}) := packingPart v.val
  apply from_skeleton cut part
  · rintro ⟨⟨b,u⟩|c,h⟩
    · trivial
    · exact fun hc => h ((deletionKind_connector g c).mp hc)
  · by_cases h : cut = some (.inr 0)
    · have ha : g = some (.inr 0) := (deletionKind_connector g 0).mp h
      refine ⟨⟨.inr 1,by rw [ha]; simp⟩,?_⟩
      simp [part,packingPart,rootPart,h]
    · refine ⟨⟨.inr 0,fun he => h ((deletionKind_connector g 0).mpr he)⟩,?_⟩
      simp [part,packingPart,rootPart,h]
  · rintro ⟨⟨b,u⟩|b,hu⟩ ⟨⟨c,v⟩|c,hv⟩ h
    · have hb : b = c := Sum.inl.inj h
      subst c
      exact surviving_block_reachable hm g b u v hu hv
    · cases h
    · cases h
    · have hb : b = c := Sum.inr.inj h
      subst c
      exact Reachable.refl _
  · rintro (b|a) (c|d) h
    · cases h
    · obtain ⟨hn,hs|hs⟩ := h
      · obtain ⟨h,r⟩ := hs
        exact ⟨⟨.inl (b,portA),cut_kind_central g b r⟩,
          ⟨.inr d,fun e => hn ((deletionKind_connector g d).mpr e)⟩,rfl,rfl,Or.inl ⟨rfl,h⟩⟩
      · obtain ⟨h,r⟩ := hs
        exact ⟨⟨.inl (b,portB m),cut_kind_outer g b r⟩,
          ⟨.inr d,fun e => hn ((deletionKind_connector g d).mpr e)⟩,rfl,rfl,Or.inr ⟨rfl,h⟩⟩
    · obtain ⟨hn,hs|hs⟩ := h
      · obtain ⟨h,r⟩ := hs
        exact ⟨⟨.inr a,fun e => hn ((deletionKind_connector g a).mpr e)⟩,
          ⟨.inl (c,portA),cut_kind_central g c r⟩,rfl,rfl,Or.inl ⟨rfl,h⟩⟩
      · obtain ⟨h,r⟩ := hs
        exact ⟨⟨.inr a,fun e => hn ((deletionKind_connector g a).mpr e)⟩,
          ⟨.inl (c,portB m),cut_kind_outer g c r⟩,rfl,rfl,Or.inr ⟨rfl,h⟩⟩
    · obtain ⟨ha,hd,he⟩ := h
      exact ⟨⟨.inr a,fun e => ha ((deletionKind_connector g a).mpr e)⟩,
        ⟨.inr d,fun e => hd ((deletionKind_connector g d).mpr e)⟩,rfl,rfl,he⟩

theorem packingGraph_delete (m : ℕ) (hm : 1 ≤ m) (S : Finset (PackingVertex m))
    (hS : S.card < 2) : ((packingGraph m).induce ((S : Set (PackingVertex m))ᶜ)).Connected := by
  by_cases h : S.card = 0
  · obtain rfl := Finset.card_eq_zero.mp h
    have he : (((∅ : Finset (PackingVertex m)) : Set (PackingVertex m))ᶜ) =
        {x | (none : Option (PackingVertex m)) ≠ some x} := by ext v; simp
    rw [he]
    exact packingGraph_delete_option m hm none
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    have he : ((({v} : Finset (PackingVertex m)) : Set (PackingVertex m))ᶜ) =
        {x | some v ≠ some x} := by ext u; simp [eq_comm]
    rw [he]
    exact packingGraph_delete_option m hm (some v)
