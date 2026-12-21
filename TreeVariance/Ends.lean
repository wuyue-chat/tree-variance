module

public import TreeVariance.Layout
public import TreeVariance.Branches

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open SimpleGraph
namespace TV

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {S T U : Finset α}
  {r u : α} {t : Tree}

omit [DecidableEq α] in
lemma Spans.change (h : Spans G S r) (hu : u ∈ S) : Spans G S u := by
  refine ⟨hu,?_⟩
  intro f hf e
  apply h.2 f _ e
  by_contra bad
  exact h.2 (fun x => ¬ f x) bad (fun i a j b adj h' k => h' (e j b i a adj.symm k))
    u hu hf

lemma Layout.spans (h : Layout G S r t) : Spans G S r := by
  induction h with
  | point => simp [Spans]
  | @join A B v w x y b _ _ ih jh =>
    refine ⟨mem_union_left _ b.left,?_⟩
    intro f hf e z hz
    rcases mem_union.mp hz with l|l
    · exact ih.2 f hf (fun i a j a' => e i (mem_union_left _ a) j (mem_union_left _ a')) z l
    · have g := e v (mem_union_left _ b.left) w (mem_union_right _ b.right) b.adj hf
      exact jh.2 f g (fun i a j a' => e i (mem_union_right _ a) j (mem_union_right _ a')) z l

open scoped Classical in
def valence (G : SimpleGraph α) (U : Finset α) (x : α) := (U.filter (G.Adj x)).card

def Thin (G : SimpleGraph α) (U : Finset α) := ∀ i ∈ U, valence G U i ≤ 2

omit [DecidableEq α] in
lemma valence_mono (g : S ⊆ T) (x : α) : valence G S x ≤ valence G T x :=
  by classical exact card_le_card (filter_subset_filter _ g)

omit [DecidableEq α] in
lemma Bridge.flip (b : Bridge G S T r u) : Bridge G T S u r :=
  ⟨b.right,b.left,b.dis.symm,b.adj.symm,fun i hi j hj a =>
    (b.only j hj i hi a.symm).symm⟩

lemma Bridge.left_degree (b : Bridge G S T r u) (i : α) (h : i ∈ S) :
    valence G (S ∪ T) i = valence G S i + if i = r then 1 else 0 := by
  classical
  unfold valence
  rw [filter_union,card_union_of_disjoint (b.dis.mono (filter_subset _ _) (filter_subset _ _))]
  by_cases e : i = r
  · subst i
    have k : (T.filter (G.Adj r)) = {u} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_filter.mpr ⟨b.right,b.adj⟩))
      intro j hj
      obtain ⟨a,c⟩ := mem_filter.mp hj
      exact mem_singleton.mpr (b.only r h j a c).2
    simp [k]
  · have k : (T.filter (G.Adj i)) = ∅ := eq_empty_of_forall_notMem fun j hj =>
      e (b.only i h j (mem_filter.mp hj).1 (mem_filter.mp hj).2).1
    simp [e,k]

lemma Bridge.right_degree (b : Bridge G S T r u) (i : α) (h : i ∈ T) :
    valence G (S ∪ T) i = valence G T i + if i = u then 1 else 0 := by
  rw [union_comm]
  exact b.flip.left_degree i h

lemma Layout.degree (h : Layout G U r t) : valence G U r = t.children.length := by
  induction h with
  | point => simp [valence,Tree.children]
  | join b _ _ ih _ => rw [b.left_degree _ b.left,ih]; simp [Tree.children]

lemma Layout.endpoint (h : Layout G U r t) :
    ∃ i ∈ U, valence G U i ≤ 1 ∧ (i = r → t = .leaf) := by
  induction h with
  | point =>
    refine ⟨_,mem_singleton_self _,?_,fun _ => rfl⟩
    rw [Layout.degree (Layout.point _)]
    exact Nat.zero_le 1
  | @join A B v w x y b ix iy _ ih =>
    obtain ⟨j,hj,hk,hl⟩ := ih
    refine ⟨j,mem_union_right _ hj,?_,fun e => (disjoint_left.mp b.dis b.left (e ▸ hj)).elim⟩
    rw [b.right_degree _ hj]
    by_cases e : j=w
    · subst j
      rw [iy.degree,hl rfl]
      simp [Tree.children]
    · simpa [e] using hk

lemma Layout.path_counts (h : Layout G U r t) (thin : Thin G U) (e : valence G U r ≤ 1) :
    t.law.all = chain t.size ∧ t.law.no = chain (t.size-1) := by
  induction h with
  | point => exact ⟨rfl,rfl⟩
  | @join A B v w x y b ix iy _ ih =>
    rw [b.left_degree _ b.left,ix.degree,ite_eq_left rfl] at e
    have xx : x=Tree.leaf := by cases x with
      | leaf => rfl
      | graft => simp [Tree.children] at e
    have f : Thin G B := fun i hi =>
      (valence_mono subset_union_right _).trans (thin i (mem_union_right _ hi))
    have q := thin w (mem_union_right _ b.right)
    rw [b.right_degree _ b.right,ite_eq_left rfl] at q
    obtain ⟨lo,hi⟩ := ih f (by omega)
    subst x
    rw [Tree.law_graft,Tree.size_graft,Tree.size_leaf]
    change ((Jet.atSize 0).pair y.law.all).mix ((Jet.atSize 1).pair y.law.no) = _ ∧
      (Jet.atSize 0).pair y.law.all = _
    rw [lo,hi,show (Jet.atSize 0).pair (chain y.size) = chain y.size by
      ext <;> simp [Jet.atSize,Jet.pair]]
    have hy := y.size_pos
    generalize y.size = n at *
    cases n with
    | zero => omega
    | succ n => rw [Nat.add_comm 1]; exact ⟨rfl,rfl⟩

end TV
