module

public import TreeVariance.Counting
public import TreeVariance.Stars

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open SimpleGraph
namespace TV


variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {S T U : Finset α} {r u : α}

/-- Connectedness on a subset, in the form of an induction principle. -/
def Spans (G : SimpleGraph α) (S : Finset α) (r : α) : Prop :=
  r ∈ S ∧ ∀ P : α → Prop, P r →
    (∀ i ∈ S, ∀ j ∈ S, G.Adj i j → P i → P j) → ∀ i ∈ S, P i

omit [DecidableEq α] in
lemma spans_all [Fintype α] (h : G.Connected) (r : α) : Spans G univ r := by
  refine ⟨mem_univ _,?_⟩
  intro P hi f j _
  have z (v w : α) (p : G.Walk v w) : P v → P w := by
    induction p with
    | nil => exact id
    | cons adj _ ih => exact fun e => ih (f _ (mem_univ _) _ (mem_univ _) adj e)
  exact (h r j).elim fun p => z r j p hi

omit [DecidableEq α] in
lemma Spans.singleton (h : Spans G S r) (e : ∀ j ∈ S, ¬G.Adj r j) :
    ∀ j ∈ S, j = r := by
  refine h.2 (· = r) rfl ?_
  intro i _ j hj a hi
  subst i
  exact (e j hj a).elim

lemma spans_left (h : Spans G (S ∪ T) r) (b : Bridge G S T r u) : Spans G S r := by
  refine ⟨b.left,?_⟩
  intro P h0 f
  have e := h.2 (fun v => v ∈ S → P v) (fun _ => h0)
  have g : ∀ i ∈ S ∪ T, ∀ j ∈ S ∪ T, G.Adj i j → (i ∈ S → P i) → j ∈ S → P j := by
    intro i hi j _ a k hj
    rcases mem_union.mp hi with l|l
    · exact f i l j hj a (k l)
    · rw [(b.only j hj i l a.symm).1]; exact h0
  exact fun i hi => e g i (mem_union_left _ hi) hi

lemma spans_right (h : Spans G (S ∪ T) r) (b : Bridge G S T r u) : Spans G T u := by
  refine ⟨b.right,?_⟩
  intro P h0 f
  have e := h.2 (fun v => v ∈ T → P v) (fun h => (disjoint_left.mp b.dis b.left h).elim)
  have g : ∀ i ∈ S ∪ T, ∀ j ∈ S ∪ T, G.Adj i j → (i ∈ T → P i) → j ∈ T → P j := by
    intro i hi j _ a k hj
    rcases mem_union.mp hi with l|l
    · rw [(b.only i l j hj a).2]; exact h0
    · exact f i l j hj a (k l)
  exact fun i hi => e g i (mem_union_right _ hi) hi

lemma cut_edge (hg : G.IsAcyclic) (hr : r ∈ U) (hu : u ∈ U) (ha : G.Adj r u) :
    ∃ S T, S ∪ T = U ∧ Bridge G S T r u := by
  classical
  let P := (G.deleteEdges {s(r,u)}).Reachable r
  have h0 : P r := Reachable.rfl
  have h1 : ¬P u := isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hg ha)
  refine ⟨U.filter P,U.filter (fun x => ¬P x),?_,mem_filter.mpr ⟨hr,h0⟩,
    mem_filter.mpr ⟨hu,h1⟩,?_,ha,?_⟩
  · ext v
    simp only [mem_filter,mem_union]
    tauto
  · exact disjoint_left.mpr fun i a b => (mem_filter.mp b).2 (mem_filter.mp a).2
  · intro i hi j hj a
    have pi := (mem_filter.mp hi).2
    have pj := (mem_filter.mp hj).2
    by_cases eq : s(i,j) = s(r,u)
    · rcases Sym2.eq_iff.mp eq with h|⟨rfl,rfl⟩
      · exact h
      exact (h1 pi).elim
    · have e : (G.deleteEdges {s(r,u)}).Adj i j :=
        deleteEdges_adj.mpr ⟨a,fun h => eq (Set.mem_singleton_iff.mp h)⟩
      exact (pj (pi.trans e.reachable)).elim

inductive Layout (G : SimpleGraph α) : Finset α → α → Tree → Prop
  | point (v) : Layout G {v} v .leaf
  | join {A B v w t u} : Bridge G A B v w → Layout G A v t → Layout G B w u →
      Layout G (A ∪ B) v (.graft t u)

theorem layout_of (hg : G.IsAcyclic) (h : Spans G U r) : ∃ t, Layout G U r t := by
  induction U using Finset.strongInductionOn generalizing r with
  | _ U ih =>
    by_cases e : ∃ j ∈ U, G.Adj r j
    · obtain ⟨j,hj,ha⟩ := e
      obtain ⟨S,T,eq,b⟩ := cut_edge hg h.1 hj ha
      have s : S ⊂ U := by
        rw [← eq]
        exact (ssubset_iff_of_subset subset_union_left).mpr
          ⟨j,mem_union_right _ b.right,disjoint_left.mp b.dis.symm b.right⟩
      have t : T ⊂ U := by
        rw [← eq]
        exact (ssubset_iff_of_subset subset_union_right).mpr
          ⟨r,mem_union_left _ b.left,disjoint_left.mp b.dis b.left⟩
      rw [← eq] at h ⊢
      obtain ⟨x,hx⟩ := ih _ s (spans_left h b)
      obtain ⟨y,hy⟩ := ih _ t (spans_right h b)
      exact ⟨_,Layout.join b hx hy⟩
    · push Not at e
      have eq : U = {r} := Subset.antisymm (fun i hi => mem_singleton.mpr (h.singleton e i hi))
        (singleton_subset_iff.mpr h.1)
      rw [eq]
      exact ⟨_,Layout.point _⟩

namespace Layout
variable {t : Tree}

lemma size (h : Layout G U r t) : t.size = U.card := by
  induction h with
  | point => simp
  | join b _ _ i j => simp [card_union_of_disjoint b.dis,i,j]

lemma counts (h : Layout G U r t) : t.law = rooted G U r := by
  induction h with
  | point => rw [rooted_point,Tree.law_leaf]
  | join b _ _ i j => rw [Tree.law_graft,b.factor,i,j]

lemma hub (h : Layout G U r t) :
    t.Hub ↔ ∀ x ∈ U, x = r ∨ G.Adj r x := by
  induction h with
  | point => simp [Tree.Hub]
  | @join A B r u t s b it is hi _ =>
    rw [Tree.Hub,hi]
    constructor
    · rintro ⟨e,rfl⟩ x hx
      rcases mem_union.mp hx with h|h
      · exact e x h
      · have hb : B = {u} := by cases is; rfl
        rw [hb,mem_singleton] at h
        exact Or.inr (h.symm ▸ b.adj)
    intro h
    have e : B = {u} := by
      refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr b.right)
      rcases h x (mem_union_right _ hx) with rfl|a
      · exact (disjoint_left.mp b.dis b.left hx).elim
      exact mem_singleton.mpr (b.only r b.left x hx a).2
    refine ⟨fun x hx => h x (mem_union_left _ hx),(Tree.size_one s).mp ?_⟩
    rw [is.size,e,card_singleton]

end Layout

end TV
