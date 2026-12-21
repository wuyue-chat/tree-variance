module

public import TreeVariance.Stars

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Tree

variable {s B N H r : ℝ} {t u : Tree}

def W (t : Tree) := (t.size:ℝ)/4 - max t.V t.V₀ - fee t.p t.a

@[simp] lemma W_leaf : leaf.W = 0 := by
  norm_num [W,fee,loss,excess,len,max_def]

/-- At a node, s is the total length of its children, B their total fee,
and r the slack they contribute. Both conditional variances are covered. -/
structure Est (t : Tree) (s B N H r : ℝ) : Prop where
  pool : Pool s (1-t.d) B N H
  odds : E s ≤ (1-t.p) / t.p
  no : t.V₀ + B + r ≤ ((t.size:ℝ)-1)/4
  yes : t.V₁ + B + r ≤ ((t.size:ℝ)-1)/4

lemma Est.factor (e : Est t s B N H r) : t.p*(1+E s) ≤ 1 := by
  have a := (le_div_iff₀ t.p_pos).mp e.odds
  linarith

lemma Est.total (e : Est t s B N H r) :
    t.V + B + r ≤ ((t.size:ℝ)-1)/4 + gain t.p t.d := by
  rw [var_eq,gain]
  linarith only [mul_le_mul_of_nonneg_left e.no (by linarith [t.p_half] : 0 ≤ 1-t.p),
    mul_le_mul_of_nonneg_left e.yes t.p_pos.le]

lemma Est.out (e : Est t s B N H r) : r ≤ t.W := by
  have h := local_estimate e.pool t.p_pos t.p_half e.factor
  rw [sub_sub_cancel,charge] at h
  have g : 0 ≤ gain t.p t.d := by
    unfold gain
    have hp := t.p_pos
    have hu : 0 ≤ 1-t.p := by linarith [t.p_half]
    positivity
  rw [W,le_sub_iff_add_le,le_sub_comm, max_le_iff,a]
  exact ⟨by linarith only [h,e.total],by linarith only [h,e.no,g]⟩

lemma Est.step (e : Est t s B N H r) (u : Tree) :
    Est (graft t u) (s+len u.p) (B+fee u.p u.a) (N+loss u.a)
      (H+excess u.p u.a) (r+u.W) := by
  have a0 : u.V + fee u.p u.a + u.W ≤ (u.size:ℝ)/4 := by
    unfold W
    linarith only [le_max_left u.V u.V₀]
  have a1 : u.V₀ + fee u.p u.a + u.W ≤ (u.size:ℝ)/4 := by
    unfold W
    linarith only [le_max_right u.V u.V₀]
  have hP := u.p_pos
  have hQ := u.p_half
  constructor
  · rw [d_graft,show 1-(t.d-u.a)=1-t.d+u.a by ring]
    exact e.pool.join (Pool.single hP hQ u.a)
  · rw [odds_graft]
    have hl := (len_pos hP hQ).le
    apply le_trans (E_add e.pool.len0 hl)
    exact mul_le_mul e.odds ((le_div_iff₀ (by linarith : 0<1-u.p)).mpr (E_len hP hQ))
      (E_pos hl).le ((E_pos e.pool.len0).le.trans e.odds)
  · rw [V₀_graft,size_graft,Nat.cast_add]
    linarith only [e.no,a0]
  · rw [V₁_graft,size_graft,Nat.cast_add]
    linarith only [e.yes,a1]

/-- Total reserve inherited from all the children. -/
def carried : Tree → ℝ
  | leaf => 0
  | graft v w => carried v + w.W

theorem estimate (t : Tree) : ∃ s B N H, Est t s B N H t.carried := by
  induction t with
  | leaf =>
    refine ⟨0,0,0,0,?_⟩
    constructor
    · simpa using Pool.nil
    all_goals norm_num [E,carried]
  | graft t u it _ =>
    obtain ⟨s,B,N,H,e⟩ := it
    exact ⟨_,_,_,_,e.step u⟩

theorem carry_le (t : Tree) : t.carried ≤ t.W := by
  obtain ⟨_,_,_,_,e⟩ := estimate t
  exact e.out

/-- A root with a leaf child has a discount of at least 3/20. -/
theorem support_bound (t : Tree) :
    (graft t leaf).V + 3/20 + t.carried ≤ (graft t leaf).size / (4:ℝ) := by
  obtain ⟨s,B,N,H,e⟩ := estimate t
  have a := e.step leaf
  have z : 1/2-(N+loss leaf.a) ≤ 1-(graft t leaf).d := by
    norm_num [loss]; linarith [e.pool.lower]
  have l := support_estimate a.pool (graft t leaf).p_pos (graft t leaf).p_half a.factor z
  rw [sub_sub_cancel] at l
  linarith only [l,a.total,W_leaf]

end Tree

end TV
