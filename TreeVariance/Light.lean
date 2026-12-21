module

public import TreeVariance.Fans

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Tree

variable {k : ℕ} {t : Tree}

lemma tail_fee (hk : 6 ≤ k) :
    fee (center k).p (center k).a ≤ 0.06 := by
  have m : 3/5*((k:ℝ)/2-1)^2 + ((k:ℝ)/2-1)/2 ≤ 0.06*(1+2^k) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have a : (6:ℝ) ≤ k := by exact_mod_cast hk
      rw [Nat.cast_succ,pow_succ (2:ℝ) k]
      nlinarith only [ih,a,sq_nonneg ((k:ℝ)-6)]
  have b : q k*(3/5*((k:ℝ)/2-1)^2 + ((k:ℝ)/2-1)/2) ≤ 0.06 := by
    rw [q,one_div,inv_mul_le_iff₀ (by positivity)]
    linarith
  have a : (6:ℝ) ≤ k := by exact_mod_cast hk
  rw [Tree.a,(parameters k).1,(parameters k).2.1]
  have nq := q_pos k
  have l := (len_pos nq ((q_small (by omega : 1 ≤ k)).trans (by norm_num)))
  have ne := mul_nonpos_of_nonneg_of_nonpos nq.le (by linarith : 1-(k:ℝ)/2 ≤ 0)
  have y : q k ≤ len (q k) := by
    nlinarith only [len_id ((q_small (by omega : 1 ≤ k)).trans (by norm_num)),mul_pos l nq]
  have z : (-(q k*(1-(k:ℝ)/2)))^2 / len (q k) ≤ q k*(1-(k:ℝ)/2)^2 := by
    rw [div_le_iff₀ l]
    linarith only [mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ q k*(1-(k:ℝ)/2)^2)]
  rw [fee,excess,loss,max_eq_left (neg_nonneg.mpr ne),
    max_eq_right (show q k*(1-(k:ℝ)/2)-3*len (q k)/4 ≤ 0 by linarith)]
  norm_num only [show (0:ℝ)^2=0 by norm_num,zero_div]
  linarith only [z,b]

lemma center_W (hk : 1 ≤ k) : 0.15 ≤ (center k).W := by
  rw [W,le_sub_iff_add_le,le_sub_comm,max_le_iff,center_size,center_V,
      (parameters k).2.2.1,Nat.cast_add,Nat.cast_one]
  by_cases h : k < 6
  · rw [a,(parameters k).1,(parameters k).2.1]
    interval_cases k <;> norm_num [q,starVal,gain,fee,loss,excess,len,max_def]
  have a := tail_fee (by omega : 6 ≤ k)
  constructor <;> linarith [star_spread hk]

lemma outer_W (hk : 1 ≤ k) : 0.15 ≤ (outer k).W := by
  have ep := outer_params hk
  have ne : 0 ≤ (outer k).d := by
    by_contra! u
    have m := ep.2.1
    unfold a at m
    linarith [mul_neg_of_pos_of_neg (outer k).p_pos u]
  have f : fee (outer k).p (outer k).a ≤ 0.06 := by
    have hp := (outer k).p_half
    have aux := fee_pos_side (outer k).p_pos hp ne (N:=0.1) (by norm_num)
      (by linarith [ep.2.2.2])
    apply aux.trans
    have v := pow_le_pow_left₀ (by linarith : 0 ≤ 0.1+(1-2*(outer k).p)/3)
      (by linarith [ep.1] : 0.1+(1-2*(outer k).p)/3 ≤ 1/6) 2
    exact (mul_le_mul hp v (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have h := star_spread (by omega : 1 ≤ k+1)
  rw [Nat.cast_succ] at h
  rw [W,le_sub_iff_add_le,le_sub_comm,max_le_iff,outer_V,outer_V₀,
    show (outer k).size = 1+(k+1) by simp [outer,center_size]]
  push_cast
  constructor <;> linarith [star_spread hk]

/-- The two possible root positions on a nontrivial star. -/
inductive Light : Tree → Prop
  | hub (k : ℕ) : 1 ≤ k → Light (center k)
  | tip (k : ℕ) : 1 ≤ k → Light (outer k)

lemma Light.W_bound (h : t.Light) : 0.15 ≤ t.W := by
  cases h with
  | hub _ hk => exact center_W hk
  | tip _ hk => exact outer_W hk

lemma Light.spread (h : t.Light) :
    t.V+0.21 ≤ (t.size:ℝ)/4 ∧ t.V₀+0.21 ≤ (t.size:ℝ)/4 := by
  cases h with
  | hub k hk =>
    rw [center_size,Nat.cast_succ,center_V,(parameters k).2.2.1]
    exact ⟨star_spread hk,by linarith⟩
  | tip k hk =>
    rw [outer_V,outer_V₀,show (outer k).size = 1+(k+1) by simp [outer,center_size]]
    have f := star_spread (by omega : 1 ≤ k+1)
    push_cast at f ⊢
    constructor <;> linarith [star_spread hk]

end Tree
end TV
