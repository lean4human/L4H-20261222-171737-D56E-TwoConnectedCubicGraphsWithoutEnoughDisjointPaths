import CycleAvoid

open SimpleGraph Finset

abbrev Cut := Option ((Block × Bool) ⊕ Connector)

def cutConnector (cut : Cut) (c : Connector) : Prop := cut = some (.inr c)

def cutBlockPort (cut : Cut) (b : Block) (side : Bool) : Prop := cut = some (.inl (b,side))

def skeletonEdge (cut : Cut) : PackingPart → PackingPart → Prop
  | .inl b,.inr c =>
    ¬ cutConnector cut c ∧ ((c = centralPort b ∧ ¬ cutBlockPort cut b false) ∨
      (c = outerPort b ∧ ¬ cutBlockPort cut b true))
  | .inr c,.inl b =>
    ¬ cutConnector cut c ∧ ((c = centralPort b ∧ ¬ cutBlockPort cut b false) ∨
      (c = outerPort b ∧ ¬ cutBlockPort cut b true))
  | .inr c,.inr d => ¬ cutConnector cut c ∧ ¬ cutConnector cut d ∧ directLink c d
  | .inl _,.inl _ => False

instance (cut : Cut) (u v : PackingPart) : Decidable (skeletonEdge cut u v) := by
  cases u <;> cases v <;> unfold skeletonEdge cutConnector cutBlockPort <;> infer_instance

def available (cut : Cut) : PackingPart → Prop
  | .inl _ => True
  | .inr c => ¬ cutConnector cut c

instance (cut : Cut) (u : PackingPart) : Decidable (available cut u) := by
  cases u <;> unfold available cutConnector <;> infer_instance

def rootPart (cut : Cut) : PackingPart :=
  if cut = some (.inr 0) then .inr 1 else .inr 0

def growReach (cut : Cut) (seen : Finset PackingPart) : Finset PackingPart :=
  seen ∪ Finset.univ.filter (fun u => ∃ v ∈ seen, skeletonEdge cut v u)

def reached (cut : Cut) (i : ℕ) : Finset PackingPart :=
  Nat.rec {rootPart cut} (fun _ s => growReach cut s) i

theorem skeleton_all (cut : Cut) (v : PackingPart) (hv : available cut v) :
    v ∈ reached cut 8 := by
  have h : ∀ c : Cut, ∀ u : PackingPart, available c u → u ∈ reached c 8 := by
    decide +kernel
  exact h cut v hv

theorem from_skeleton {V : Type} {G : SimpleGraph V} (cut : Cut) (part : V → PackingPart)
    (hv : ∀ v : V, available cut (part v))
    (hroot : ∃ v, part v = rootPart cut)
    (hfibre : ∀ v w, part v = part w → G.Reachable v w)
    (hlift : ∀ i j, skeletonEdge cut i j → ∃ v w, part v = i ∧ part w = j ∧ G.Adj v w) :
    G.Connected := by
  obtain ⟨r,hr⟩ := hroot
  have reach (n : ℕ) : ∀ v, part v ∈ reached cut n → G.Reachable r v := by
    induction n with
    | zero =>
      intro v h
      exact hfibre r v (hr.trans (Finset.mem_singleton.mp h).symm)
    | succ n ih =>
      intro v h
      have hs : part v ∈ growReach cut (reached cut n) := h
      rcases Finset.mem_union.mp hs with hm|hm
      · exact ih v hm
      · obtain ⟨i,hi,he⟩ := (Finset.mem_filter.mp hm).2
        obtain ⟨x,y,hx,hy,ha⟩ := hlift i (part v) he
        exact (ih x (hx ▸ hi)).trans (ha.reachable.trans (hfibre y v hy))
  rw [connected_iff]
  exact ⟨fun u v => (reach 8 u (skeleton_all cut _ (hv u))).symm.trans
    (reach 8 v (skeleton_all cut _ (hv v))),⟨r⟩⟩
