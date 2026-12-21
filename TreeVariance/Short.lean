module

public import TreeVariance.Branches

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Tree

variable {t u : Tree} {P : ℝ}

/-- The only rooted two-vertex tree. -/
def edge := graft leaf leaf

lemma size_two : t.size = 2 ↔ t = edge := by
  cases t with
  | leaf => simp [edge]
  | graft t u =>
    have h := t.size_pos
    have j := u.size_pos
    simp only [size_graft,edge,graft.injEq,← size_one]
    omega

lemma size_three (h : t.size = 3) : t = graft edge leaf ∨ t = graft leaf edge := by
  cases t with
  | leaf => simp at h
  | graft t u =>
    rw [size_graft] at h
    have := t.size_pos
    have := u.size_pos
    simp only [graft.injEq,← size_one,← size_two]
    omega

lemma size_four (h : t.size = 4) :
    t = graft (graft edge leaf) leaf ∨ t = graft (graft leaf edge) leaf ∨
    t = graft edge edge ∨ t = graft leaf (graft edge leaf) ∨ t = graft leaf (graft leaf edge) := by
  cases t with
  | leaf => simp at h
  | graft t u =>
    rw [size_graft] at h
    have := t.size_pos
    have := u.size_pos
    rcases (show t.size=3 ∨ t.size=2 ∨ t.size=1 by omega) with a|a|a
    · rw [(size_one u).mp (by omega)]
      rcases size_three a with rfl|rfl <;> simp
    · rw [size_two.mp a,size_two.mp (by omega : u.size=2)]; simp
    · rw [(size_one t).mp a]
      rcases size_three (show u.size=3 by omega) with rfl|rfl <;> simp

@[simp] lemma edge_p : edge.p = 1/3 := by
  norm_num [p,edge,Split.single,Split.join]
@[simp] lemma edge_a : edge.a = 1/6 := by norm_num [a,edge,p,Split.single,Split.join]
@[simp] lemma edge_size : edge.size = 2 := rfl
lemma leaf_C (P : ℝ) : C P leaf = 1/4-slope-P/4 := by
  simp [C,A,D]; ring
lemma edge_C (P : ℝ) : C P edge = 2/9-2*slope+P/36 := by
  norm_num [C,A,D,edge,var_eq,p,Split.single,Split.join]
  ring

lemma three_data (h : t.size=3) :
    0.1316 ≤ t.A ∧ -0.04612 ≤ t.D ∧ t.a ≤ 0.343 ∧
    (t.p < 1/4 → 0.0335 ≤ t.D) := by
  rcases size_three h with rfl|rfl <;>
    norm_num [A,D,V,V₀,a,d,p,edge,law,Split.single,Split.join,Split.all,Jet.mix,Jet.pair,
      Jet.var,Jet.mean,Jet.atSize] <;>
    repeat' first | constructor | linarith [slope_range.2]

lemma four_data (h : t.size=4) :
    0.0797 ≤ t.A ∧ 0.0422 ≤ t.D ∧
    (t.a ≤ 1/4 ∨ 0.33 ≤ t.A) ∧ (t.p < 1/4 → 0.33 ≤ t.A) := by
  rcases size_four h with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [A,D,V,V₀,a,d,p,edge,law,Split.single,Split.join,Split.all,Jet.mix,Jet.pair,
      Jet.var,Jet.mean,Jet.atSize] <;>
    repeat' first | constructor | linarith [slope_range.2]


lemma three_p (h : t.size=3) (hp : 1/4 ≤ t.p) : t.p = 2/5 := by
  rcases size_three h with rfl|rfl <;>
    norm_num [p,edge,law,Split.single,Split.join,Split.all,Jet.mix,Jet.pair,
      Jet.atSize] at *

lemma four_choice (h : t.size=4) :
    3/8 ≤ t.p ∨ 0.11 ≤ t.D := by
  rcases size_four h with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [D,V₀,p,edge,law,Split.single,Split.join,Split.all,Jet.mix,Jet.pair,
      Jet.var,Jet.mean,Jet.atSize] <;> linarith [slope_range.2]

end Tree
end TV
