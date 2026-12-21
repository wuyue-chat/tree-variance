module

public import TreeVariance.TwoPairs

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Tree

variable {u v w : Tree} {P : ℝ}

/-- Four affine lower bounds, paired with upper bounds on vacancy. -/
def Tag (P x L : ℝ) :=
  (x=3/4 ∧ 0.0937-0.0847*P ≤ L) ∨
  (x=1 ∧ 0.0937-0.0532*P ≤ L) ∨
  (x=5/8 ∧ 0.0797-0.0375*P ≤ L) ∨
  (x=1 ∧ 0.0797+0.0303*P ≤ L)

lemma Branch.tag (h : Branch u P) (n : 3 ≤ u.size) :
    ∃ x, 1-u.p ≤ x ∧ Tag P x (C P u) := by
  by_cases e : u.size = 4
  · have f := four_data e
    rcases four_choice e with m|m
    · exact ⟨5/8,by linarith,Or.inr (Or.inr (Or.inl
        ⟨rfl,by linarith [C_mono h f.1 f.2.1]⟩))⟩
    exact ⟨1,by linarith [u.p_pos],Or.inr (Or.inr (Or.inr
      ⟨rfl,by linarith [C_mono h f.1 m]⟩))⟩
  rcases lt_or_ge u.p (1/4) with j|j
  · exact ⟨1,by linarith [u.p_pos],Or.inr (Or.inl ⟨rfl,h.rare n e j⟩)⟩
  exact ⟨3/4,by linarith,Or.inl ⟨rfl,h.sharp n e j⟩⟩

lemma tags_two {x y L M : ℝ} (hp : 0 < P) (a : Tag P x L) (b : Tag P y M)
    (he : P ≤ (1-P)*(1-edge.p)*(x*y)) :
    0.19155 ≤ C P edge + L + M := by
  rw [edge_C]
  rw [edge_p] at he
  rcases a with ⟨rfl,A⟩|⟨rfl,A⟩|⟨rfl,A⟩|⟨rfl,A⟩ <;> rcases b with ⟨rfl,B⟩|⟨rfl,B⟩|⟨rfl,B⟩|⟨rfl,B⟩ <;>
    linarith only [hp,he,A,B,slope_range.2]

set_option maxHeartbeats 5000000 in
lemma tags_three {x y z L M N : ℝ} (hp : 0 < P) (a : Tag P x L) (b : Tag P y M) (c : Tag P z N)
    (he : P ≤ (1-P)*x*(y*z)) :
    0.19155 ≤ L + M + N := by
  rcases a with ⟨rfl,A⟩|⟨rfl,A⟩|⟨rfl,A⟩|⟨rfl,A⟩ <;> rcases b with ⟨rfl,B⟩|⟨rfl,B⟩|⟨rfl,B⟩|⟨rfl,B⟩ <;>
    rcases c with ⟨rfl,D⟩|⟨rfl,D⟩|⟨rfl,D⟩|⟨rfl,D⟩ <;> linarith only [hp,he,A,B,D]

lemma triple_long (a : Branch u P) (b : Branch v P) (c : Branch w P)
    (he : P = (1-P)*(1-u.p)*((1-v.p)*(1-w.p)))
    (hu : 2 ≤ u.size) (hv : 3 ≤ v.size) (hw : 3 ≤ w.size) :
    0.19155 ≤ C P u + C P v + C P w := by
  obtain ⟨y,hy,t⟩ := b.tag hv
  obtain ⟨z,hz,r⟩ := c.tag hw
  have hP : 0 ≤ 1-P := by linarith [a.half]
  have hU : 0 ≤ 1-u.p := by linarith [u.p_half]
  have hV : 0 ≤ 1-v.p := by linarith [v.p_half]
  have hW : 0 ≤ 1-w.p := by linarith [w.p_half]
  have hh := mul_le_mul hy hz hW (hV.trans hy)
  rcases hu.eq_or_lt with d|d
  · obtain rfl := size_two.mp d.symm
    exact tags_two a.pos t r (he.le.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hP hU)))
  obtain ⟨x,hx,m⟩ := a.tag d
  exact tags_three a.pos m t r (he.le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx hP) hh
    (mul_nonneg hV hW) (mul_nonneg hP (hU.trans hx))))

lemma Branch.not_edge (h : Branch u P) (k : P ≤ 1/3) (n : u ≠ edge) : 0.0638 ≤ C P u := by
  by_cases e : u=leaf
  · subst u
    linarith [h.leaf_bound.2]
  have f := mt (size_one u).mp e
  have g := mt size_two.mp n
  exact (h.long (by have := u.size_pos; omega)).2 k

lemma triple_leaf (a : Branch leaf P) (b : Branch v P) (c : Branch w P)
    (he : P = (1-P)*(1-leaf.p)*((1-v.p)*(1-w.p))) :
    0.2016 ≤ C P leaf + C P v + C P w := by
  obtain ⟨hp,h⟩ := a.leaf_bound
  rw [p_leaf] at he
  by_cases e : v = edge
  · subst v
    rw [edge_p] at he
    by_cases f : w = edge
    · subst w
      rw [edge_p] at he
      linarith [b.any]
    have g : P ≤ 1/4 := by nlinarith only [he,hp,w.p_pos]
    linarith [c.not_edge hp f,b.any]
  by_cases f : w = edge
  · subst w
    rw [edge_p] at he
    have g : P ≤ 1/4 := by nlinarith only [he,hp,v.p_pos]
    linarith [b.not_edge hp e,c.any]
  linarith [b.not_edge hp e,c.not_edge hp f]

/-- A comparison in which the branch order has been sorted. -/
def TripleGoal (P : ℝ) (u v w : Tree) : Prop :=
    goal (u.size+v.size+w.size+1) + slope ≤
    C P u+C P v+C P w + P*(1-P)*(1-u.a-v.a-w.a)^2

lemma triple_sorted (a : Branch u P) (b : Branch v P) (c : Branch w P)
    (he : P = (1-P)*(1-u.p)*((1-v.p)*(1-w.p)))
    (uv : u.size ≤ v.size) (vw : v.size ≤ w.size) : TripleGoal P u v w := by
  have hp := a.pos
  have hq := a.half
  have g := mul_nonneg (mul_nonneg hp.le (by linarith : 0 ≤ 1-P))
    (sq_nonneg (1-u.a-v.a-w.a))
  have un := u.size_pos
  unfold TripleGoal
  by_cases le : u.size=1
  · obtain rfl := (size_one u).mp le
    have n := goal_small (n:=leaf.size+v.size+w.size+1) (by omega)
    linarith only [n,g,triple_leaf a b c he,slope_range.2]
  by_cases ve : v.size=2
  · obtain rfl := size_two.mp ve
    obtain rfl := size_two.mp (show u.size=2 by omega)
    rw [edge_p] at he
    rcases (show w.size=2 ∨ 3 ≤ w.size by omega) with e|e
    · obtain rfl := size_two.mp e
      rw [edge_p] at he
      have x : P = 8/35 := by linarith
      rw [x,edge_C,edge_a,edge_size]
      norm_num [goal,pathGap,pathVal,chain,Jet.var,Jet.mean,Jet.atSize,Jet.mix,Jet.pair]
      linarith
    have l : 2/11 ≤ P := by nlinarith only [he,hq,w.p_half]
    have h : P ≤ 4/13 := by nlinarith only [he,hq,w.p_pos]
    rw [edge_a]
    have n := goal_big (n:=edge.size+edge.size+w.size+1) (by omega)
    linarith only [two_pairs c e l h,slope_range.2,n]
  have f := goal_big (n:=u.size+v.size+w.size+1) (by omega)
  linarith only [f,triple_long a b c he (by omega) (by omega) (by omega),g,slope_range.2]

end Tree
end TV
