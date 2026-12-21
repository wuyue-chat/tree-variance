module

public import TreeVariance.Layout
public import TreeVariance.ShortDouble

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open SimpleGraph
namespace TV


variable {α : Type*} [Fintype α] {G : SimpleGraph α}

/-- An average over all independent vertex subsets, with the empty set included. -/
def variance (G : SimpleGraph α) : ℝ :=
  let A := sets G univ
  (∑ I ∈ A, (I.card:ℝ)^2) / A.card - ((∑ I ∈ A, (I.card:ℝ)) / A.card)^2

/-- Among trees, having a vertex adjacent to all others characterizes stars. -/
def IsStar (G : SimpleGraph α) : Prop := ∃ r, ∀ i, i = r ∨ G.Adj r i

lemma variance_of_layout [DecidableEq α] {t : Tree} {r : α} (h : Layout G univ r t) :
    variance G = t.V := by
  unfold variance Tree.V
  rw [h.counts,rooted_all]
  simp [Jet.var,Jet.mean,stats]

theorem star_variance (h : G.IsTree) (e : IsStar G) :
    variance G = starVal (Fintype.card α - 1) := by
  classical
  obtain ⟨r,hr⟩ := e
  obtain ⟨t,ht⟩ := layout_of h.isAcyclic (spans_all h.connected r)
  rw [variance_of_layout ht,Tree.hub_eq (ht.hub.mpr fun x _ => hr x),ht.size,card_univ]

lemma at_leaf [DecidableEq α] (h : G.IsTree) (e : ¬IsStar G) :
    ∃ (r : α) (t : Tree), Layout G univ r (t.graft .leaf) := by
  classical
  have : Nontrivial α := by
    by_contra! hn
    obtain ⟨r⟩ := h.connected.nonempty
    exact e ⟨r,fun i => Or.inl (Subsingleton.elim _ _)⟩
  obtain ⟨x,hd⟩ := h.exists_vert_degree_one_of_nontrivial
  obtain ⟨r,hr,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
  let S := (univ : Finset α).erase x
  have b : Bridge G S {x} r x := by
    refine ⟨mem_erase.mpr ⟨hr.ne.symm,mem_univ _⟩,mem_singleton_self _,
      disjoint_singleton_right.mpr (notMem_erase _ _),hr.symm,?_⟩
    intro i _ j hj a
    obtain rfl := mem_singleton.mp hj
    exact ⟨hu i a.symm,rfl⟩
  have eq : S ∪ {x} = univ := by simp [S]
  have ha := spans_all h.connected r
  rw [← eq] at ha
  obtain ⟨t,ht⟩ := layout_of h.isAcyclic (spans_left ha b)
  exact ⟨r,t,eq ▸ Layout.join b ht (Layout.point x)⟩


namespace Tree

variable {k l : ℕ}

lemma compare_side (hk : 1 ≤ k) (a : k ≤ l) :
    ((center k).graft (center l)).V + starGap ≤ starVal (k+(l+1)) ∧
    ((center k).graft (outer l)).V + starGap ≤ starVal (k+(1+(l+1))) := by
  by_cases h : l ≤ 9
  · rw [H_eq,J_eq]
    exact short_comparison hk a h
  have u := long_side (by omega : 10 ≤ l) (Light.hub _ hk)
  have v := long_side (by omega : 10 ≤ l) (Light.tip _ hk)
  rw [center_size,center_flip] at u
  rw [show (outer k).size = 1+(k+1) by simp [outer,center_size],outer_flip] at v
  rw [show k+(l+1)=l+(k+1) by omega,show k+(1+(l+1))=l+(1+(k+1)) by omega]
  exact ⟨u,v⟩

lemma double_all (hk : 1 ≤ k) {u : Tree} (h : Light u) :
    ((center k).graft u).V + starGap ≤ starVal (k+u.size) := by
  cases h with
  | hub l hl =>
    rw [center_size]
    rcases le_total k l with a|a
    · exact (compare_side hk a).1
    rw [center_flip,show k+(l+1)=l+(k+1) by omega]
    exact (compare_side hl a).1
  | tip l hl =>
    rw [show (outer l).size = 1+(l+1) by simp [outer,center_size]]
    rcases le_total k l with a|a
    · exact (compare_side hk a).2
    rw [outer_flip,show k+(1+(l+1))=l+(1+(k+1)) by omega]
    exact (compare_side hl a).2

theorem nonstar {t : Tree} (h : ¬t.Hub) : (graft t leaf).V + starGap ≤ starVal t.size := by
  cases shape t with
  | bush k => exact (h (center_hub k)).elim
  | @one t k u e eq _ _ =>
    have m : t.size = k+1+u.size := by rw [eq.sz,size_graft,center_size]
    rw [eq.more.V_eq,m]
    exact double_all (by omega) e
  | @many t e =>
    have a := support_bound t
    rw [size_graft,size_leaf,Nat.cast_add,Nat.cast_one] at a
    unfold starGap
    linarith only [a,e,star_large (high_size e)]

end Tree

/-- The uniform independent-set size of every nonstar tree has variance
strictly separated from that of the star, uniformly in the number of vertices. -/
theorem nonstar_gap (h : G.IsTree) (e : ¬IsStar G) :
    variance G + starGap ≤ starVal (Fintype.card α - 1) := by
  classical
  obtain ⟨r,t,ht⟩ := at_leaf h e
  have nh : ¬t.Hub := fun a => e ⟨r,fun i =>
    ht.hub.mp ⟨a,rfl⟩ i (mem_univ _)⟩
  rw [variance_of_layout ht,← card_univ,← ht.size,Tree.size_graft,Tree.size_leaf,
    Nat.add_sub_cancel]
  exact Tree.nonstar nh

/-- Sharp upper bound for every finite tree, with the equality case. -/
theorem maximum (h : G.IsTree) :
    variance G ≤ starVal (Fintype.card α - 1) ∧
      (variance G = starVal (Fintype.card α - 1) ↔ IsStar G) := by
  by_cases e : IsStar G
  · simp [star_variance h e,e]
  have z := nonstar_gap h e
  unfold starGap at z
  exact ⟨by linarith,⟨fun eq => by linarith,star_variance h⟩⟩

end TV
