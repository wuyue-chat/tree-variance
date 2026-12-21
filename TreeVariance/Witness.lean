module

public import TreeVariance.Minimum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open SimpleGraph
namespace TV


variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {U : Finset α}
  {r : α} {t : Tree}

lemma Layout.handshake (h : Layout G U r t) :
    (∑ i ∈ U, valence G U i) + 2 = 2 * U.card := by
  induction h with
  | point =>
    rename_i v
    rw [sum_singleton,(Layout.point (G:=G) v).degree]
    simp [Tree.children]
  | @join A B v w x y b _ _ i j =>
    rw [sum_union b.dis,card_union_of_disjoint b.dis,
      Finset.sum_congr (s₂:=A) rfl (fun x hx => b.left_degree x hx),
      Finset.sum_congr (s₂:=B) rfl (fun x hx => b.right_degree x hx)]
    simp [sum_add_distrib,b.left,b.right]
    omega

lemma Layout.isTree [Fintype α] (h : Layout G univ r t) : G.IsTree := by
  classical
  apply isTree_iff_connected_and_card.mpr
  constructor
  · rw [connected_iff_exists_forall_reachable]
    exact ⟨r,fun w => h.spans.2 (G.Reachable r) Reachable.rfl
      (fun _ _ _ _ a r => r.trans a.reachable) w (mem_univ _)⟩
  have m := h.handshake
  have e (v : α) : valence G univ v = G.degree v := by
    unfold valence
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext
    simp
  simp_rw [e] at m
  rw [sum_degrees_eq_twice_card_edges,edgeFinset_card,card_univ] at m
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

open TV.Tree

/-- Subdivide each edge of a three-leaf star exactly once. -/
def claw : SimpleGraph (Fin 7) := SimpleGraph.fromRel fun x y =>
  (x=0 ∧ 1 ≤ y.val ∧ y.val ≤ 3) ∨ (1 ≤ x.val ∧ y.val = x.val+3)

local instance : DecidableRel claw.Adj := by
  intro i j
  unfold claw
  rw [fromRel_adj]
  infer_instance

def tripod : Tree := graft (graft (graft leaf edge) edge) edge

theorem claw_layout : Layout claw univ 0 tripod := by
  have a : Layout claw ({1} ∪ {4}) 1 edge :=
    Layout.join (by constructor <;> decide) (Layout.point _) (Layout.point _)
  have b : Layout claw ({2} ∪ {5}) 2 edge :=
    Layout.join (by constructor <;> decide) (Layout.point _) (Layout.point _)
  have c : Layout claw ({3} ∪ {6}) 3 edge :=
    Layout.join (by constructor <;> decide) (Layout.point _) (Layout.point _)
  rw [show (univ : Finset (Fin 7)) =
    (({0} ∪ ({1} ∪ {4})) ∪ ({2} ∪ {5})) ∪ ({3} ∪ {6}) by decide]
  exact Layout.join (by constructor <;> decide)
    (Layout.join (by constructor <;> decide)
      (Layout.join (by constructor <;> decide) (Layout.point _) a) b) c

theorem path_witness : claw.IsTree ∧ ¬Thin claw univ ∧ variance claw = pathVal 7+pathGap := by
  have v : variance claw = pathVal 7+pathGap := by
    rw [variance_of_layout claw_layout]
    norm_num [V,law,tripod,TV.Tree.edge,Split.single,Split.join,Split.all,Jet.var,Jet.mean,
      Jet.mix,Jet.pair,Jet.atSize,pathVal,pathGap,chain]
  refine ⟨claw_layout.isTree,?_,v⟩
  intro e
  have m := e 0 (mem_univ _)
  rw [claw_layout.degree] at m
  simp [tripod,children] at m


/-- Vertices 0 and 7 each have five private leaves. Vertex 6 joins them. -/
def twin : SimpleGraph (Fin 13) := SimpleGraph.fromRel fun x y =>
  (x=0 ∧ 1 ≤ y.val ∧ y.val ≤ 6) ∨ (x=6 ∧ y=7) ∨ (x=7 ∧ 8 ≤ y.val)

local instance : DecidableRel twin.Adj := by
  intro i j
  unfold twin
  rw [fromRel_adj]
  infer_instance

theorem twin_layout : Layout twin univ 0 ((center 5).graft (outer 5)) := by
  have h0_0 : Layout twin {0} 0 (center 0) := Layout.point _
  have h0_1 : Layout twin ({0} ∪ {1}) 0 (center 1) :=
    Layout.join (by constructor <;> decide) h0_0 (Layout.point _)
  have h0_2 : Layout twin (({0} ∪ {1}) ∪ {2}) 0 (center 2) :=
    Layout.join (by constructor <;> decide) h0_1 (Layout.point _)
  have h0_3 : Layout twin ((({0} ∪ {1}) ∪ {2}) ∪ {3}) 0 (center 3) :=
    Layout.join (by constructor <;> decide) h0_2 (Layout.point _)
  have h0_4 : Layout twin (((({0} ∪ {1}) ∪ {2}) ∪ {3}) ∪ {4}) 0 (center 4) :=
    Layout.join (by constructor <;> decide) h0_3 (Layout.point _)
  have h0_5 : Layout twin ((((({0} ∪ {1}) ∪ {2}) ∪ {3}) ∪ {4}) ∪ {5}) 0 (center 5) :=
    Layout.join (by constructor <;> decide) h0_4 (Layout.point _)
  have h7_0 : Layout twin {7} 7 (center 0) := Layout.point _
  have h7_1 : Layout twin ({7} ∪ {8}) 7 (center 1) :=
    Layout.join (by constructor <;> decide) h7_0 (Layout.point _)
  have h7_2 : Layout twin (({7} ∪ {8}) ∪ {9}) 7 (center 2) :=
    Layout.join (by constructor <;> decide) h7_1 (Layout.point _)
  have h7_3 : Layout twin ((({7} ∪ {8}) ∪ {9}) ∪ {10}) 7 (center 3) :=
    Layout.join (by constructor <;> decide) h7_2 (Layout.point _)
  have h7_4 : Layout twin (((({7} ∪ {8}) ∪ {9}) ∪ {10}) ∪ {11}) 7 (center 4) :=
    Layout.join (by constructor <;> decide) h7_3 (Layout.point _)
  have h7_5 : Layout twin ((((({7} ∪ {8}) ∪ {9}) ∪ {10}) ∪ {11}) ∪ {12}) 7 (center 5) :=
    Layout.join (by constructor <;> decide) h7_4 (Layout.point _)
  have j : Layout twin ({6} ∪ ((((({7} ∪ {8}) ∪ {9}) ∪ {10}) ∪ {11}) ∪ {12})) 6 (outer 5) :=
    Layout.join (by constructor <;> decide) (Layout.point _) h7_5
  rw [show (univ : Finset (Fin 13)) = ((((({0} ∪ {1}) ∪ {2}) ∪ {3}) ∪ {4}) ∪ {5}) ∪ ({6} ∪ ((((({7} ∪ {8}) ∪ {9}) ∪ {10}) ∪ {11}) ∪ {12})) by decide]
  exact Layout.join (by constructor <;> decide) h0_5 j

theorem star_witness : twin.IsTree ∧ ¬IsStar twin ∧ variance twin + starGap = starVal 12 := by
  have v : variance twin + starGap = starVal 12 := by
    rw [variance_of_layout twin_layout,J_eq]
    norm_num [Jval,q,starVal,gain,starGap]
  refine ⟨twin_layout.isTree,?_,v⟩
  intro e
  have m := star_variance twin_layout.isTree e
  rw [Fintype.card_fin,show 13-1=12 by rfl] at m
  unfold starGap at v
  linarith only [v,m]

/-- Universal additive constants cannot exceed the two examples. -/
theorem sharpness (a b : ℝ)
    (pa : ∀ (G : SimpleGraph (Fin 7)), G.IsTree → ¬ Thin G univ →
      pathVal 7 + a ≤ variance G)
    (pb : ∀ (G : SimpleGraph (Fin 13)), G.IsTree → ¬ IsStar G →
      variance G + b ≤ starVal 12) :
    a ≤ pathGap ∧ b ≤ starGap := by
  obtain ⟨i,j,k⟩ := path_witness
  obtain ⟨x,y,z⟩ := star_witness
  exact ⟨by linarith only [k,pa _ i j],by linarith only [z,pb _ x y]⟩


omit [DecidableEq α] in
/-- Sharp dimension-independent stability inequalities, with explicit constants. -/
theorem stability [Fintype α] [DecidableRel G.Adj] (h : G.IsTree) :
    ((∃ v, 3 ≤ G.degree v) →
      pathVal (Fintype.card α) + 3239 / 1416100 ≤ variance G) ∧
    ((∀ v, ∃ i, i ≠ v ∧ ¬G.Adj v i) →
      variance G + 13416563815200 / 74942973755521 ≤ starVal (Fintype.card α - 1)) := by
  constructor
  · rintro ⟨v,hv⟩
    exact nonpath_gap h (fun w => by have := thin_iff.mp w v; omega)
  · intro e
    refine nonstar_gap h ?_
    rintro ⟨v,m⟩
    obtain ⟨i,ne,f⟩ := e v
    exact (m i).elim ne f

end TV
