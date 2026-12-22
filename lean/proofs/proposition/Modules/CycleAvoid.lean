import Graph

open SimpleGraph

/-- Clockwise offsets from a removed vertex enumerate the surviving cycle vertices. -/
def afterCut {n : ℕ} (v : Fin (n+1)) (i : Fin n) : {u : Fin (n+1) // u ≠ v} :=
  ⟨v + i.succ,by
    intro h
    have he : v+i.succ = v+0 := by rw [add_zero]; exact h
    have h0 : i.succ = 0 := add_left_cancel he
    have hv := congrArg Fin.val h0
    change i.val+1=0 at hv
    omega⟩

theorem afterCut_surjective {n : ℕ} (v : Fin (n+1)) : Function.Surjective (afterCut v) := by
  intro ⟨u,hu⟩
  let d := u-v
  have hd : d ≠ 0 := by intro h; exact hu (sub_eq_zero.mp h)
  have hpos : 0 < d.val := by
    by_contra! h
    apply hd
    apply Fin.ext
    change d.val = 0
    omega
  let i : Fin n := ⟨d.val-1,by have := d.isLt; omega⟩
  refine ⟨i, Subtype.ext ?_⟩
  change v+i.succ=u
  have he : i.succ = d := by
    apply Fin.ext
    change d.val-1+1=d.val
    omega
  rw [he]
  dsimp [d]
  rw [add_comm v,sub_add_cancel]

theorem reachable_of_consecutive {n : ℕ} {V : Type} {G : SimpleGraph V} (f : Fin n → V)
    (h : ∀ (i j : Fin n), j.val = i.val+1 → G.Adj (f i) (f j)) (i j : Fin n) :
    G.Reachable (f i) (f j) := by
  suffices H : ∀ (i j : Fin n), i.val ≤ j.val → G.Reachable (f i) (f j) by
    rcases le_total i.val j.val with hij|hji
    · exact H i j hij
    · exact (H j i hji).symm
  intro i j hij
  induction J : j.val using Nat.strong_induction_on generalizing j with
  | h x ih =>
    by_cases he : i = j
    · subst j
      exact Reachable.refl _
    · have hne : i.val ≠ j.val := fun e => he (Fin.ext e)
      have hlt : i.val < j.val := by omega
      let j' : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
      exact (ih j'.val (by dsimp [j']; omega) j' (by dsimp [j']; omega) rfl).trans
        ((h j' j (by dsimp [j']; omega)).reachable)

theorem cycle_afterCut_preconnected (n : ℕ) (hn : 2 ≤ n) (v : Fin (n+1)) :
    ((cycleGraph (n+1)).induce {x | x ≠ v}).Preconnected := by
  intro a b
  obtain ⟨i,rfl⟩ := afterCut_surjective v a
  obtain ⟨j,rfl⟩ := afterCut_surjective v b
  apply reachable_of_consecutive (afterCut v) _ i j
  intro i j h
  rw [SimpleGraph.induce_adj,cycleGraph_adj']
  right
  have hsub : (v+j.succ) - (v+i.succ) = (1 : Fin (n+1)) := by
    rw [add_sub_add_left_eq_sub]
    apply sub_eq_iff_eq_add.mpr
    apply Fin.ext
    rw [Fin.val_add,Fin.val_succ,Fin.val_succ]
    have ho : (1 : Fin (n+1)).val=1 := by change 1 % (n+1) = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [ho,Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  rw [show (↑(afterCut v j) - ↑(afterCut v i) : Fin (n+1)) = 1 from hsub]
  change 1 % (n+1) = 1
  exact Nat.mod_eq_of_lt (by omega)
