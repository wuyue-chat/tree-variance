module

public import TreeVariance.Spacing

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open SimpleGraph
namespace TV


variable {α : Type*} {G : SimpleGraph α} {U S T : Finset α} {x : α}

lemma Z_pos (G : SimpleGraph α) (S : Finset α) : 0 < (stats (sets G S)).z := by
  have f : 0 < (sets G S).card := card_pos.mpr ⟨∅,by simp [independent]⟩
  simpa [stats] using f

section
variable [DecidableEq α]

lemma separate_variance (b : Disjoint S T) (a : ∀ i ∈ S, ∀ j ∈ T, ¬G.Adj i j) :
    localVar G (S ∪ T) = localVar G S + localVar G T := by
  have f (I) (hi : I ∈ sets G S) (J) (hj : J ∈ sets G T) :
      I ∪ J ∈ sets G (S ∪ T) := by
    obtain ⟨m,n⟩ := mem_sets.mp hi
    obtain ⟨q,r⟩ := mem_sets.mp hj
    refine mem_sets.mpr ⟨union_subset_union m q,?_⟩
    intro i gi j gj
    rcases mem_union.mp gi with y|y <;> rcases mem_union.mp gj with z|z
    · exact n i y j z
    · exact a i (m y) j (q z)
    · exact fun h => a j (m z) i (q y) h.symm
    · exact r i y j z
  have g := stats_pair b (fun I hi => (mem_sets.mp hi).1) (fun J hj => (mem_sets.mp hj).1)
    f (fun I hi => ⟨(mem_sets.mp hi).1,restrict_sets hi,restrict_sets hi⟩)
  unfold localVar
  rw [g,Jet.pair_var (Z_pos _ _) (Z_pos _ _)]

lemma local_upper (hg : G.IsAcyclic) (h : Spans G U x) :
    GapLE starGap (localVar G U) (starVal (U.card-1)) := by
  classical
  obtain ⟨t,ht⟩ := layout_of hg h
  obtain ⟨v,hv,h1,_⟩ := ht.endpoint
  have sp := h.change hv
  by_cases leaf : ∃ r ∈ U, G.Adj v r
  · obtain ⟨r,hr,a⟩ := leaf
    let L := U.erase v
    have b : Bridge G L {v} r v := by
      refine ⟨mem_erase.mpr ⟨a.ne.symm,hr⟩,mem_singleton_self _,
        disjoint_singleton_right.mpr (notMem_erase _ _),a.symm,?_⟩
      intro i hi j hj g
      obtain rfl := mem_singleton.mp hj
      exact ⟨card_le_one.mp h1 i (mem_filter.mpr ⟨(mem_erase.mp hi).2,g.symm⟩)
        r (mem_filter.mpr ⟨hr,a⟩), rfl⟩
    have e : L ∪ {v} = U := by rw [union_comm,singleton_union,insert_erase hv]
    have s := h.change hr
    rw [← e] at s
    obtain ⟨y,hy⟩ := layout_of hg (spans_left s b)
    have lay : Layout G U r (Tree.graft y .leaf) := e ▸ Layout.join b hy (Layout.point v)
    rw [lay.var,← lay.size]
    by_cases j : y.Hub
    · exact .inl (Tree.hub_eq (t:=y.graft .leaf) ⟨j,rfl⟩)
    rw [Tree.size_graft,Tree.size_leaf,Nat.add_sub_cancel]
    exact .inr (Tree.nonstar j)
  push Not at leaf
  have a : U = {v} := Subset.antisymm (fun i hi => mem_singleton.mpr (sp.singleton leaf i hi))
    (singleton_subset_iff.mpr hv)
  rw [a,(Layout.point (G:=G) v).var]
  left; norm_num [starVal,gain]

end

variable [Fintype α]
open SimpleGraph.ConnectedComponent

open scoped Classical in
def pieces (G : SimpleGraph α) (K : Finset G.ConnectedComponent) :=
  univ.filter fun i => G.connectedComponentMk i ∈ K

lemma pieces_spans (k : G.ConnectedComponent) : ∃ r, Spans G (pieces G {k}) r := by
  classical
  induction k using ConnectedComponent.ind with
  | _ r =>
    have e (i : α) : i ∈ pieces G {G.connectedComponentMk r} ↔ G.Reachable i r := by
      simp [pieces,ConnectedComponent.eq]
    refine ⟨r,(e r).mpr Reachable.rfl,?_⟩
    intro f p d i hi
    have j (v w : α) (y : G.Walk v w) (u : G.Reachable v r) (g : f v) : f w := by
      induction y with
      | nil => exact g
      | cons a _ ih =>
        have q := a.symm.reachable.trans u
        exact ih q (d _ ((e _).mpr u) _ ((e _).mpr q) a g)
    exact ((e i).mp hi).symm.elim fun y => j _ _ y Reachable.rfl p

lemma assemble (hg : G.IsAcyclic) (K : Finset G.ConnectedComponent) :
    let S := pieces G K
    K.card ≤ S.card ∧ GapLE pathGap (lowerForest S.card K.card) (localVar G S) ∧
      GapLE starGap (localVar G S) (upperForest S.card K.card) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    have s : pieces G ∅ = ∅ := by simp [pieces]
    have a : sets G ∅ = {∅} := by ext I; simp [independent]; grind
    dsimp only
    rw [s]
    norm_num [GapLE,lowerForest,upperForest,extra,localVar,a,stats,Jet.var,Jet.mean]
  | @insert k K h ih =>
    let S := pieces G {k}
    let T := pieces G K
    obtain ⟨r,f⟩ := pieces_spans k
    have q : 1 ≤ S.card := card_pos.mpr ⟨r,f.1⟩
    have e : pieces G (insert k K) = S ∪ T := by ext; simp [S,T,pieces]
    have b : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro i y z
      simp [S,T,pieces] at y z
      exact h (y ▸ z)
    have a : ∀ i ∈ S, ∀ j ∈ T, ¬G.Adj i j := by
      intro i y j z g
      apply disjoint_left.mp b y
      simp only [T,pieces,mem_filter,mem_univ,true_and] at z ⊢
      rw [ConnectedComponent.sound g.reachable]
      exact z
    obtain ⟨k0,s,t⟩ := ih
    change K.card ≤ T.card at k0
    have lo : GapLE pathGap (lowerForest S.card 1) (localVar G S) := by
      rw [lower_single q]
      by_cases v : Thin G S
      · exact .inl (thin_var hg f v).symm
      have w := (lower_all hg f).2 v
      unfold goal at w
      right; linarith only [w]
    have hi : GapLE starGap (localVar G S) (upperForest S.card 1) := by
      simpa [upper_formula le_rfl q] using local_upper hg f
    dsimp only
    rw [e,card_union_of_disjoint b,card_insert_of_notMem h,Nat.add_comm K.card,
      separate_variance b a]
    have p0 : 0 ≤ pathGap := by norm_num [pathGap]
    have s0 : 0 ≤ starGap := by norm_num [starGap]
    have pc : pathGap ≤ pathPartitionGap := by norm_num [pathGap,pathPartitionGap]
    have sc : starGap ≤ starPartitionGap := by norm_num [starGap,starPartitionGap]
    exact ⟨by omega, ((lower_join _ _ _ _).weaken pc).trans (lo.add s p0) p0,
      (hi.add t s0).trans ((upper_join q k0).weaken sc) s0⟩

/-- Uniform isolation of both extrema for all forests, including the empty forest. -/
theorem forest_gap (h : G.IsAcyclic) :
    let n := Fintype.card α
    let k := Nat.card G.ConnectedComponent
    GapLE pathGap (lowerForest n k) (variance G) ∧ GapLE starGap (variance G) (upperForest n k) := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have g := assemble h univ
  have e : pieces G univ = univ := by simp [pieces]
  dsimp only at g ⊢
  rw [e,card_univ,card_univ,localVar_all] at g
  rw [Nat.card_eq_fintype_card]
  exact g.2


theorem forest_variance (h : G.IsAcyclic) :
    let n := Fintype.card α
    let k := Nat.card G.ConnectedComponent
    lowerForest n k ≤ variance G ∧ variance G ≤ upperForest n k := by
  have f := forest_gap h
  exact ⟨f.1.le (by norm_num [pathGap]),f.2.le (by norm_num [starGap])⟩

/-- Explicit gaps for unequal values, with equality witnessed already by connected trees. -/
theorem forest_stability (h : G.IsAcyclic) :
    let n := Fintype.card α
    let k := Nat.card G.ConnectedComponent
    (variance G ≠ lowerForest n k → lowerForest n k + 3239/1416100 ≤ variance G) ∧
    (variance G ≠ upperForest n k → variance G + 13416563815200/74942973755521 ≤ upperForest n k) := by
  have f := forest_gap h
  exact ⟨fun e => Or.resolve_left f.1 (Ne.symm e),fun e => Or.resolve_left f.2 e⟩

theorem forest_bounds (h : G.IsAcyclic) {n k : ℕ}
    (hn : Fintype.card α = n) (hK : Nat.card G.ConnectedComponent = k)
    (hk : 1 ≤ k) :
    (if n ≤ 2*k then ((2*k-n:ℕ):ℝ)/4+((n-k:ℕ):ℝ)*(2/9)
     else ((k-1:ℕ):ℝ)*(2/9)+pathVal (n-2*k+2)) ≤ variance G ∧
    variance G ≤ ((k-1:ℕ):ℝ)/4+starVal (n-k) := by
  have f := forest_variance h
  have a := h.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card (α:=α),hn,hK] at a
  have e : k ≤ n := by omega
  dsimp only at f
  rw [hn,hK,upper_formula hk e] at f
  split
  · next v => rwa [lower_sparse e v] at f
  · next v => rwa [lower_dense hk (by omega)] at f

end TV
