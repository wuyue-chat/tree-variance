module

public import TreeVariance.Moments
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open SimpleGraph
namespace TV


variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {S T U : Finset α} {r u : α}

/-- A subset of vertices, with no edge between any two chosen vertices. -/
def independent (G : SimpleGraph α) (I : Finset α) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j

open scoped Classical in
def sets (G : SimpleGraph α) (S : Finset α) :=
  S.powerset.filter (independent G)

omit [DecidableEq α] in
@[simp] theorem mem_sets {I : Finset α} :
    I ∈ sets G S ↔ I ⊆ S ∧ independent G I := by simp [sets]

def off (G : SimpleGraph α) (S : Finset α) (r : α) :=
  (sets G S).filter fun I => r ∉ I
def onS (G : SimpleGraph α) (S : Finset α) (r : α) :=
  (sets G S).filter fun I => r ∈ I

def stats (A : Finset (Finset α)) : Jet :=
  ⟨∑ _ ∈ A, 1, ∑ I ∈ A, (I.card:ℝ), ∑ I ∈ A, (I.card:ℝ)^2⟩

def rooted (G : SimpleGraph α) (S : Finset α) (r : α) : Split :=
  ⟨stats (off G S r),stats (onS G S r)⟩

lemma rooted_all (G : SimpleGraph α) (S : Finset α) (r : α) :
    (rooted G S r).all = stats (sets G S) := by
  have f (g : Finset α → ℝ) :
      (∑ I ∈ off G S r, g I) + ∑ I ∈ onS G S r, g I = ∑ I ∈ sets G S, g I := by
    rw [add_comm]
    exact sum_filter_add_sum_filter_not (sets G S) (fun I => r ∈ I) g
  ext <;> exact f _

omit [DecidableEq α] in
lemma independent.subset {I J : Finset α} (h : independent G J) (e : I ⊆ J) :
    independent G I := fun i a j b => h i (e a) j (e b)

structure Bridge (G : SimpleGraph α) (S T : Finset α) (r u : α) : Prop where
  left : r ∈ S
  right : u ∈ T
  dis : Disjoint S T
  adj : G.Adj r u
  only : ∀ i ∈ S, ∀ j ∈ T, G.Adj i j → i = r ∧ j = u

lemma Bridge.combine (b : Bridge G S T r u)
    {I J : Finset α} (hi : I ∈ sets G S) (hj : J ∈ sets G T)
    (e : r ∉ I ∨ u ∉ J) : I ∪ J ∈ sets G (S ∪ T) := by
  obtain ⟨is,h⟩ := mem_sets.mp hi
  obtain ⟨js,k⟩ := mem_sets.mp hj
  have f (i) (a : i ∈ I) (j) (c : j ∈ J) : ¬ G.Adj i j := by
    intro ij
    obtain ⟨rfl,rfl⟩ := b.only i (is a) j (js c) ij
    exact e.elim (fun x => x a) (fun x => x c)
  refine mem_sets.mpr ⟨union_subset_union is js,?_⟩
  intro i a j c
  rcases mem_union.mp a with i'|i' <;> rcases mem_union.mp c with j'|j'
  · exact h i i' j j'
  · exact f i i' j j'
  · exact fun ij => f j j' i i' ij.symm
  · exact k i i' j j'

lemma unpair {I J : Finset α} (b : Disjoint S T) (hi : I ⊆ S) (hj : J ⊆ T) :
    ((I ∪ J) ∩ S, (I ∪ J) ∩ T) = (I,J) := by
  rw [union_inter_distrib_right,union_inter_distrib_right,inter_eq_left.mpr hi,
    inter_eq_left.mpr hj,disjoint_iff_inter_eq_empty.mp (b.mono_left hi),
    disjoint_iff_inter_eq_empty.mp (b.symm.mono_left hj),union_empty,empty_union]

lemma stats_pair {A C D : Finset (Finset α)}
    (b : Disjoint S T) (a : ∀ I ∈ A, I ⊆ S) (c : ∀ J ∈ C, J ⊆ T)
    (f : ∀ I ∈ A, ∀ J ∈ C, I ∪ J ∈ D)
    (g : ∀ I ∈ D, I ⊆ S ∪ T ∧ I ∩ S ∈ A ∧ I ∩ T ∈ C) :
    stats D = (stats A).pair (stats C) := by
  have e (w : ℝ → ℝ) :
      ∑ I ∈ D, w I.card = ∑ I ∈ A, ∑ J ∈ C, w (I.card+(J.card:ℝ)) := by
    symm
    rw [← sum_product' A C]
    apply sum_bij (fun x _ => x.1 ∪ x.2)
    · rintro ⟨I,J⟩ h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      exact f _ hi _ hj
    · rintro ⟨I,J⟩ h ⟨K,L⟩ h' eq
      obtain ⟨hi,hj⟩ := mem_product.mp h
      obtain ⟨hk,hl⟩ := mem_product.mp h'
      change I ∪ J = K ∪ L at eq
      rw [← unpair b (a I hi) (c J hj),eq,unpair b (a K hk) (c L hl)]
    · intro I hi
      obtain ⟨is,hs,ht⟩ := g I hi
      exact ⟨(I ∩ S,I ∩ T),mem_product.mpr ⟨hs,ht⟩,by
        rw [← inter_union_distrib_left,inter_eq_left.mpr is]⟩
    · rintro ⟨I,J⟩ h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      simp only [card_union_of_disjoint ((b.mono_left (a I hi)).mono_right (c J hj)),Nat.cast_add]
  ext
  · simpa [stats,Jet.pair] using e (fun _ => 1)
  · simpa [stats,Jet.pair,sum_add_distrib,sum_mul,mul_sum,mul_comm] using e id
  · have q := e (fun x => x^2)
    simp only [Jet.pair,stats,add_sq,sum_add_distrib] at *
    rw [q]
    simp only [sum_mul,mul_sum,mul_one,one_mul]
    simp only [← sum_add_distrib]
    rw [sum_comm]


lemma restrict_sets {I : Finset α} (h : I ∈ sets G U) :
    I ∩ S ∈ sets G S :=
  mem_sets.mpr ⟨inter_subset_right, (mem_sets.mp h).2.subset inter_subset_left⟩

lemma Bridge.factor (b : Bridge G S T r u) :
    rooted G (S ∪ T) r = (rooted G S r).join (rooted G T u) := by
  have q : r ∉ T := disjoint_left.mp b.dis b.left
  ext1
  · change stats (off G (S ∪ T) r) =
      (stats (off G S r)).pair (rooted G T u).all
    rw [rooted_all]
    refine stats_pair b.dis (fun _ h => (mem_sets.mp (mem_filter.mp h).1).1)
      (fun _ h => (mem_sets.mp h).1) ?_ ?_
    · intro I hi J hj
      obtain ⟨a,d⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨b.combine a hj (Or.inl d),fun h =>
        (mem_union.mp h).elim d (fun m => q ((mem_sets.mp hj).1 m))⟩
    · intro I hi
      obtain ⟨a,d⟩ := mem_filter.mp hi
      exact ⟨(mem_sets.mp a).1,mem_filter.mpr ⟨restrict_sets a,fun h =>
        d (mem_inter.mp h).1⟩,restrict_sets a⟩
  · change stats (onS G (S ∪ T) r) =
      (stats (onS G S r)).pair (stats (off G T u))
    refine stats_pair b.dis (fun _ h => (mem_sets.mp (mem_filter.mp h).1).1)
      (fun _ h => (mem_sets.mp (mem_filter.mp h).1).1) ?_ ?_
    · intro I hi J hj
      obtain ⟨a,d⟩ := mem_filter.mp hi
      obtain ⟨c,e⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨b.combine a c (Or.inr e),mem_union.mpr (Or.inl d)⟩
    · intro I hi
      obtain ⟨a,d⟩ := mem_filter.mp hi
      exact ⟨(mem_sets.mp a).1, mem_filter.mpr ⟨restrict_sets a,mem_inter.mpr ⟨d,b.left⟩⟩,
        mem_filter.mpr ⟨restrict_sets a,fun h =>
          (mem_sets.mp a).2 r d u (mem_inter.mp h).1 b.adj⟩⟩

lemma rooted_point (G : SimpleGraph α) (r : α) : rooted G {r} r = Split.single := by
  have a : off G {r} r = {∅} := by
    ext I
    simp only [off,mem_filter,mem_sets,mem_singleton]
    constructor
    · rintro ⟨⟨h,_⟩,hi⟩
      exact eq_empty_of_forall_notMem fun i e => hi ((mem_singleton.mp (h e)) ▸ e)
    · rintro rfl
      simp [independent]
  have b : onS G {r} r = {{r}} := by
    ext I
    simp only [onS,mem_filter,mem_sets,mem_singleton]
    constructor
    · rintro ⟨⟨h,_⟩,hi⟩
      exact Subset.antisymm h (singleton_subset_iff.mpr hi)
    · rintro rfl
      simp [independent]
  simp [rooted,a,b,stats,Split.single, Jet.atSize]

end TV
