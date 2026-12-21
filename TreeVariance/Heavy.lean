module

public import TreeVariance.Light

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Tree
variable {k l : ℕ} {t : Tree}

def tariff (x : ℝ) := (8/5)*x^2 + x/2

lemma hub_tariff (hk : 2 ≤ k) :
    tariff ((k:ℝ)/2-5/6) ≤ 0.17*(1+2^k) := by
  unfold tariff
  by_cases h : k < 6
  · interval_cases k <;> norm_num
  have a : 6 ≤ k := by omega
  clear h hk
  induction k, a using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have m : (6:ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_succ,pow_succ (2:ℝ) k]
    nlinarith only [ih,m,sq_nonneg ((k:ℝ)-6)]

lemma tip_tariff (hk : 1 ≤ k) :
    (3/5) * tariff ((k:ℝ)/2-0.45) ≤ 0.17*(3/5+2^k) := by
  unfold tariff
  by_cases h : k < 6
  · interval_cases k <;> norm_num
  have a : 6 ≤ k := by omega
  clear h hk
  induction k, a using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have m : (6:ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_succ,pow_succ (2:ℝ) k]
    nlinarith only [ih,m,sq_nonneg ((k:ℝ)-6)]

lemma low_d {p d : ℝ} (hp : 0 < p) (hu : p ≤ 1/2)
    (hd : 0 ≤ d) (he : d ≤ 2/3) : charge p d ≤ 0.17 := by
  have l := len_pos hp hu
  have h : p ≤ len p := by nlinarith only [len_id hu,mul_pos hp l]
  have m : p*d ≤ 3*len p/4 := by nlinarith
  rw [charge,fee,loss,excess,max_eq_right (sub_nonpos.mpr m),
    max_eq_right (neg_nonpos.mpr (mul_nonneg hp.le hd))]
  norm_num only [show (0:ℝ)^2=0 by norm_num,zero_div,gain]
  have v : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  linarith only [mul_le_mul v (pow_le_pow_left₀ hd he 2) (sq_nonneg _) (by norm_num)]

lemma high_d {d x y : ℝ} (hd : d ≤ 0) (hx : -d ≤ x)
    (hy : 1-t.p ≤ y) (m : y*tariff x ≤ 0.17*(y+2^k)) :
    charge ((center k).graft t).p d ≤ 0.17 := by
  apply (charge_neg (graft (center k) t).p_pos (graft (center k) t).p_half hd).trans
  have g : 0 < 1-t.p := by linarith [t.p_half]
  have f := g.trans_le hy
  have j : (1-t.p)/(1-t.p+2^k) ≤ y/(y+2^k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hy (by positivity : (0:ℝ) ≤ 2^k)]
  have q : tariff (-d) ≤ tariff x := by unfold tariff; nlinarith
  rw [attach_p]
  have z : 0 ≤ -d := by linarith
  apply le_trans (mul_le_mul j q (by unfold tariff; positivity) (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact m

lemma center_step (hk : 1 ≤ k) (hl : 1 ≤ l) :
    let t := (center k).graft (center l)
    charge t.p t.d ≤ 0.17 := by
  dsimp only
  rw [d_graft,(parameters k).2.1]
  have a := center_a hl
  have m : (1:ℝ) ≤ k := by exact_mod_cast hk
  rcases le_total 0 (1-(k:ℝ)/2 - (center l).a) with e|e
  · exact low_d (graft _ _).p_pos (graft _ _).p_half e (by linarith [a.1])
  have h : 2 ≤ k := by
    by_contra! g
    have z : k = 1 := by omega
    rw [z,Nat.cast_one] at e
    linarith [a.2]
  exact high_d e (by linarith [a.2]) (by linarith [(center l).p_pos])
    (show (1:ℝ)*tariff (k/2-5/6) ≤ 0.17*(1+2^k) by simpa using hub_tariff h)

lemma outer_step (k : ℕ) (hl : 1 ≤ l) :
    let t := (center k).graft (outer l)
    charge t.p t.d ≤ 0.17 := by
  dsimp only
  rw [d_graft,(parameters k).2.1]
  have a := outer_params hl
  rcases le_total 0 (1-(k:ℝ)/2 - (outer l).a) with e|e
  · exact low_d (graft _ _).p_pos (graft _ _).p_half e
      (by linarith [a.2.1, Nat.cast_nonneg (α:=ℝ) k])
  have h : 1 ≤ k := by
    by_contra! g
    rw [show k=0 by omega,Nat.cast_zero] at e
    linarith [a.2.2.1]
  exact high_d e (by linarith [a.2.2.1]) (by linarith [a.1]) (tip_tariff h)

/-- Attaching a star to the root leaves a substantial margin even after
paying for any signed influence on the parent. -/
lemma heavy (ht : t.Light)
    (hc : charge ((center k).graft t).p ((center k).graft t).d ≤ 0.17) :
    0.29 ≤ ((center k).graft t).W := by
  let u := (center k).graft t
  have q : u.V₀+0.21 ≤ ((u.size:ℝ)-1)/4 := by
    unfold u
    rw [V₀_graft,(parameters k).2.2.1,size_graft,center_size]
    push_cast
    linarith [ht.spread.1]
  have z : u.V₁+0.21 ≤ ((u.size:ℝ)-1)/4 := by
    unfold u
    rw [V₁_graft,(parameters k).2.2.2,size_graft,center_size]
    push_cast
    linarith [ht.spread.2,Nat.cast_nonneg (α:=ℝ) k]
  change gain u.p u.d + fee u.p u.a ≤ 0.17 at hc
  change 0.29 ≤ u.W
  rw [W,le_sub_iff_add_le,le_sub_comm,max_le_iff]
  have hp := u.p_pos.le
  have hq : 0 ≤ 1-u.p := by linarith [u.p_half]
  constructor
  · rw [var_eq]
    unfold gain at hc
    linarith only [hc,mul_le_mul_of_nonneg_left q hq,mul_le_mul_of_nonneg_left z hp]
  · have m : 0 ≤ gain u.p u.d := by unfold gain; positivity
    linarith only [hc,m,q]

end Tree
end TV
