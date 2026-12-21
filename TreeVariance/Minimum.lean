module

public import TreeVariance.Maximum
public import TreeVariance.Ends
public import TreeVariance.Fork

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open SimpleGraph
namespace TV


variable {α : Type*} {G : SimpleGraph α} {S T U : Finset α}
  {r u : α} {t : Tree}

def localVar (G : SimpleGraph α) (U : Finset α) := (stats (sets G U)).var

section
variable [DecidableEq α]

lemma Layout.var (h : Layout G U r t) : localVar G U = t.V := by
  rw [localVar,Tree.V,h.counts,rooted_all]

lemma Layout.ready_of_smaller (h : Layout G U r t)
    (ih : ∀ S ⊂ U, ∀ r, Spans G S r →
      lower S.card ≤ localVar G S - slope*S.card) : t.Ready := by
  induction h with
  | point => exact True.intro
  | @join A B v w x y b ix iy i j =>
    have a : A ⊂ A ∪ B := (ssubset_iff_of_subset subset_union_left).mpr
      ⟨w,mem_union_right _ b.right, disjoint_left.mp b.dis.symm b.right⟩
    have c : B ⊂ A ∪ B := (ssubset_iff_of_subset subset_union_right).mpr
      ⟨v,mem_union_left _ b.left, disjoint_left.mp b.dis b.left⟩
    refine ⟨i (fun S m => ih S (ssubset_trans m a)),
      j (fun S m => ih S (ssubset_trans m c)),?_⟩
    rw [Tree.A,iy.size,← iy.var]
    exact ih B c w iy.spans

lemma thin_var (hg : G.IsAcyclic) (h : Spans G U r) (w : Thin G U) :
    localVar G U = pathVal U.card := by
  obtain ⟨t,ht⟩ := layout_of hg h
  obtain ⟨x,hx,e,_⟩ := ht.endpoint
  obtain ⟨u,hu⟩ := layout_of hg (h.change hx)
  rw [hu.var,Tree.V,(hu.path_counts w e).1,hu.size,pathVal]

lemma lower_all (hg : G.IsAcyclic) (h : Spans G U r) :
    lower U.card ≤ localVar G U - slope * U.card ∧
    (¬Thin G U → goal U.card ≤ localVar G U - slope * U.card) := by
  induction U using Finset.strongInductionOn generalizing r with
  | _ U ih =>
    have n : 1 ≤ U.card := card_pos.mpr ⟨r,h.1⟩
    have m := path_bounds n
    by_cases w : Thin G U
    · exact ⟨by rw [thin_var hg h w]; exact m.1, fun z => (z w).elim⟩
    unfold Thin at w
    push Not at w
    obtain ⟨x,hx,he⟩ := w
    obtain ⟨t,ht⟩ := layout_of hg (h.change hx)
    have e := ht.ready_of_smaller fun S a r' h' => (ih S a h').1
    rw [ht.degree] at he
    have y := Tree.fork e he
    rw [Tree.A,ht.size,← ht.var] at y
    refine ⟨?_,fun _ => y⟩
    unfold goal pathGap at y
    linarith only [m.1,y]

end

variable [Fintype α]

lemma localVar_all (G : SimpleGraph α) : localVar G univ = variance G := by
  simp [localVar,variance,stats,Jet.var,Jet.mean]

lemma thin_iff [DecidableRel G.Adj] : Thin G univ ↔ ∀ v, G.degree v ≤ 2 := by
  have e (v : α) : valence G univ v = G.degree v := by
    unfold valence
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext
    simp
  simp [Thin,e]

/-- Every nonpath on n vertices has variance at least 3239/1416100 above the n-path. -/
theorem nonpath_gap (h : G.IsTree) (e : ¬ Thin G univ) :
    pathVal (Fintype.card α) + pathGap ≤ variance G := by
  classical
  obtain ⟨r⟩ := h.connected.nonempty
  have m := (lower_all h.isAcyclic (spans_all h.connected r)).2 e
  rw [card_univ,localVar_all] at m
  unfold goal at m
  linarith only [m]

/-- Sharp lower bound, with equality precisely when all degrees are at most two. -/
theorem minimum (h : G.IsTree) :
    pathVal (Fintype.card α) ≤ variance G ∧
      (variance G = pathVal (Fintype.card α) ↔ Thin G univ) := by
  classical
  by_cases e : Thin G univ
  · obtain ⟨r⟩ := h.connected.nonempty
    have v := thin_var h.isAcyclic (spans_all h.connected r) e
    rw [card_univ,localVar_all] at v
    exact ⟨v.ge,iff_of_true v e⟩
  have m := nonpath_gap h e
  unfold pathGap at m
  exact ⟨by linarith,⟨fun a => by linarith,fun u => (e u).elim⟩⟩

/-- Both extremal comparisons in terms of ordinary graph parameters. -/
theorem tree_variance [DecidableRel G.Adj] (h : G.IsTree) :
    pathVal (Fintype.card α) ≤ variance G ∧
    variance G ≤ starVal (Fintype.card α - 1) ∧
    (variance G = pathVal (Fintype.card α) ↔ ∀ v, G.degree v ≤ 2) ∧
    (variance G = starVal (Fintype.card α - 1) ↔ ∃ v, ∀ i, i = v ∨ G.Adj v i) :=
  ⟨(minimum h).1,(maximum h).1,(minimum h).2.trans thin_iff,(maximum h).2⟩

end TV
