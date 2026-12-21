module

public import TreeVariance.Triples

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Tree

variable {t u v w : Tree} {P : ℝ}

lemma triple (a : Branch u P) (b : Branch v P) (c : Branch w P)
    (he : P = (1-P)*(1-u.p)*((1-v.p)*(1-w.p))) : TripleGoal P u v w := by
  rcases (show u.size ≤ v.size ∧ v.size ≤ w.size ∨ u.size ≤ w.size ∧ w.size ≤ v.size ∨
      v.size ≤ u.size ∧ u.size ≤ w.size ∨ v.size ≤ w.size ∧ w.size ≤ u.size ∨
      w.size ≤ u.size ∧ u.size ≤ v.size ∨ w.size ≤ v.size ∧ v.size ≤ u.size by omega)
    with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact triple_sorted a b c he i j
  · have e := triple_sorted a c b (by linarith only [he]) i j
    unfold TripleGoal at *
    rw [show u.size+v.size+w.size = u.size+w.size+v.size by omega]
    linarith only [e]
  · have e := triple_sorted b a c (by linarith only [he]) i j
    unfold TripleGoal at *
    rw [show u.size+v.size+w.size = v.size+u.size+w.size by omega]
    linarith only [e]
  · have e := triple_sorted b c a (by linarith only [he]) i j
    unfold TripleGoal at *
    rw [show u.size+v.size+w.size = v.size+w.size+u.size by omega]
    linarith only [e]
  · have e := triple_sorted c a b (by linarith only [he]) i j
    unfold TripleGoal at *
    rw [show u.size+v.size+w.size = w.size+u.size+v.size by omega]
    linarith only [e]
  · have e := triple_sorted c b a (by linarith only [he]) i j
    unfold TripleGoal at *
    rw [show u.size+v.size+w.size = w.size+v.size+u.size by omega]
    linarith only [e]

lemma val_special {l : List Tree} {f : Tree → ℝ} {m : ℝ} (e : ∀ v ∈ l, m ≤ f v)
    (mem : u ∈ l) : f u + ((l.length:ℝ)-1)*m ≤ val f l := by
  induction l with
  | nil => simp at mem
  | cons v l ih =>
    rw [List.forall_mem_cons] at e
    rw [List.length_cons,Nat.cast_succ,val_cons]
    rcases List.mem_cons.mp mem with rfl|g
    · linarith [val_floor e.2]
    linarith [ih e.2 g,e.1]

lemma order_min {l : List Tree} (h : leaf ∉ l) : 2*l.length ≤ order l := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.length_cons,order_cons]
    have n := mt (size_one v).mp (Ne.symm h.1)
    have m := v.size_pos
    have z := ih h.2
    omega

lemma order_len (l : List Tree) : l.length ≤ order l := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.length_cons,order_cons]
    have := v.size_pos
    omega

lemma four_bound {l : List Tree} (a : ∀ u ∈ l, Branch u P)
    (p : P/(1-P) = mass l) (n : l.length=4) :
    goal (order l+1)+slope ≤ val (C P) l := by
  have j (u) (m : u ∈ l) := (a u m).any
  by_cases e : leaf ∈ l
  · have v := val_special j e
    rw [n] at v
    norm_num at v
    have z := (a _ e).leaf_bound
    linarith [z.1,z.2,goal_small (n:=order l+1) (by have := order_len l; omega),slope_range.2]
  have g := goal_big (n:=order l+1) (by have := order_min e; omega)
  by_cases h : ∃ u ∈ l, u ≠ edge
  · obtain ⟨u,m,k⟩ := h
    rcases le_or_gt P (1/3) with hp|hp
    · have v := val_special j m
      rw [n] at v
      norm_num at v
      linarith [(a _ m).not_edge hp k,slope_range.2]
    have v : ∀ w ∈ l, 0.052 ≤ C P w := by
      intro w mw
      by_cases z : w=edge
      · subst w; linarith [(a _ mw).edge_bound]
      have q := mt size_two.mp z
      have f := mt (size_one w).mp (show w ≠ leaf by rintro rfl; contradiction)
      have wn := w.size_pos
      linarith [((a _ mw).long (by omega)).1]
    have x := val_floor v
    rw [n] at x
    norm_num at x
    linarith [slope_range.2]
  push Not at h
  have eq := List.eq_replicate_of_mem h
  rw [n] at eq
  rw [eq] at p ⊢
  norm_num [List.replicate,mass_cons,mass_nil,val_cons,val_nil] at p ⊢
  rw [div_eq_iff] at p
  · rw [edge_C]
    linarith [slope_range.2,goal_big (n:=9) (by omega)]
  · have x : edge ∈ l := by simp [eq]
    linarith [(a _ x).half]

lemma list3 {l : List Tree} (e : l.length = 3) :
    ∃ u v w, l = [u,v,w] := by
  rcases l with _|⟨u,_|⟨v,_|⟨w,_|⟨x,l⟩⟩⟩⟩ <;> simp at e ⊢

/-- Every branch point forces an absolute positive excess above the path. -/
theorem fork (h : t.Ready) (m : 3 ≤ t.children.length) :
    goal t.size ≤ t.A := by
  have j : ∀ v ∈ t.children, Branch v t.p := fun _ e => h.branch e
  have r := t.odds
  have z := t.size_eq
  have a := t.A_eq
  have y := t.d_eq
  have hp := t.p_pos
  have hq : 0 < 1-t.p := by linarith [t.p_half]
  have w : 0 ≤ t.p*(1-t.p)*t.d^2 := by positivity
  rcases (show t.children.length=3 ∨ t.children.length=4 ∨ 5 ≤ t.children.length by omega)
    with e|e|e
  · obtain ⟨u,v,b,eq⟩ := list3 e
    rw [eq] at j r z a y
    simp only [List.forall_mem_cons,mass_cons,mass_nil,mul_one,order_cons,order_nil,add_zero,
      val_cons,val_nil] at j r z a y
    rw [div_eq_iff hq.ne'] at r
    have x := triple j.1 j.2.1 j.2.2.1 (by linarith only [r])
    unfold TripleGoal at x
    rw [z,← add_assoc u.size]
    rw [y] at a
    linarith only [x,a]
  · rw [z]
    linarith only [four_bound j r e,w,a]
  have v := val_floor (l:=t.children) (f:=C t.p) (b:=0.04333) (fun _ m => (j _ m).any)
  have f : (5:ℝ) ≤ t.children.length := by exact_mod_cast e
  linarith only [v,f,w,a,slope_range.2,goal_small (n:=t.size) (by have := order_len t.children; omega)]

end Tree

end TV
