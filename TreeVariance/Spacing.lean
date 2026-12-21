module

public import TreeVariance.ForestValues

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV


/-- If the component orders are prescribed, moving away from the best
order partition costs more than merely moving away from the best tree. -/
def pathPartitionGap : ℝ := 79/3528
def starPartitionGap : ℝ := 51157296513/283673412100

/-- A comparison with an excluded open interval. -/
def GapLE (d a b : ℝ) : Prop := a = b ∨ a+d ≤ b

namespace GapLE
variable {d e a b c x y : ℝ}
lemma weaken (h : GapLE d a b) (w : e ≤ d) : GapLE e a b := by
  rcases h with h|h
  · exact .inl h
  exact .inr (by linarith only [h,w])
lemma le (h : GapLE d a b) (w : 0 ≤ d) : a ≤ b := by
  rcases h with h|h <;> linarith
lemma trans (h : GapLE d a b) (g : GapLE d b c) (w : 0 ≤ d) : GapLE d a c := by
  rcases h with h|h
  · rwa [h]
  exact .inr (h.trans (g.le w))
lemma add (h : GapLE d a b) (g : GapLE d x y) (w : 0 ≤ d) :
    GapLE d (a+x) (b+y) := by
  have u := g.le w
  rcases h with h|h
  · rcases g with g|g
    · exact .inl (by rw [h,g])
    exact .inr (by linarith)
  exact .inr (by linarith)
end GapLE

lemma mixed_gap {a b : ℤ} (ha : a < 0) (hb : 0 < b) :
    extra (a+b) + pathPartitionGap ≤ extra a + extra b := by
  unfold pathPartitionGap
  conv_rhs => lhs; rw [extra,ite_eq_left ha.le]
  have p : (1:ℝ) ≤ (-a:ℤ) := by exact_mod_cast (show 1 ≤ -a by omega)
  have x := one_loss
  rcases le_or_gt (a+b) 0 with e|e
  · rw [extra,ite_eq_left e]
    push_cast
    have b' : (0:ℝ)<b := by exact_mod_cast hb
    nlinarith only [(extra_up hb).1,mul_pos b' (show 0 < H 1-H 2 by linarith)]
  linarith only [(extra_up e).2.1,(extra_up hb).1,
    mul_le_mul_of_nonneg_right p (show 0 ≤ H 1-H 2 by linarith),x]

lemma extra_large {a : ℤ} (h : 3 ≤ a) : 0.0503 ≤ extra a := by
  have e := (path_bounds (n:=a.toNat+2) (by omega)).1
  have k : 0.0937 ≤ lower (a.toNat+2) := by
    unfold lower; split_ifs <;> first | omega | norm_num
  rw [extra,ite_eq_right (by omega),H_two,H]
  linarith only [k,e,slope_range.1]

lemma extra_long {a : ℤ} (h : 5 ≤ a) : extra a ≤ 0.0582 := by
  have e := (path_bounds (n:=a.toNat+2) (by omega)).2
  have k : cap (a.toNat+2) ≤ 0.1015 := by
    unfold cap; split_ifs <;> first | omega | norm_num
  rw [extra,ite_eq_right (by omega),H_two,H]
  linarith only [k,e,slope_range.2]

lemma extra_pair : extra (2+2) + pathPartitionGap = extra 2 + extra 2 := by
  norm_num [extra,H,pathPartitionGap,pathVal,chain,Jet.var,Jet.mean,Jet.mix,Jet.pair,Jet.atSize]
  ring

lemma extra_positive_gap {a b : ℤ} (ha : 0<a) (hb : 0<b) (o : a ≤ b) :
    extra (a+b) + pathPartitionGap ≤ extra a+extra b := by
  by_cases h : a=1
  · subst a
    have q : 0.088 ≤ extra 1 := by
      norm_num [extra,H,pathVal,chain,Jet.var,Jet.mean,Jet.mix,Jet.pair,Jet.atSize]
      linarith only [slope_range.2]
    unfold pathPartitionGap
    linarith only [q,(extra_up hb).1,(extra_up (add_pos ha hb)).2.2 (by omega)]
  by_cases m : b=2
  · have j : a=2 := by omega
    rw [m,j]
    exact extra_pair.le
  unfold pathPartitionGap
  linarith only [(extra_up ha).1,extra_large (a:=b) (by omega),extra_long (a:=a+b) (by omega)]

lemma extra_gap (a b : ℤ) : GapLE pathPartitionGap (extra (a+b)) (extra a+extra b) := by
  by_cases h : a=0
  · left; simp [h,extra]
  by_cases g : b=0
  · left; simp [g,extra]
  rcases lt_or_gt_of_ne h with u|u <;> rcases lt_or_gt_of_ne g with v|v
  · left
    rw [extra,extra,extra,ite_eq_left (by omega),ite_eq_left u.le,ite_eq_left v.le]
    push_cast
    ring
  · exact .inr (mixed_gap u v)
  · rw [add_comm a,add_comm (extra a)]
    exact .inr (mixed_gap v u)
  · right
    rcases le_total a b with w|w
    · exact extra_positive_gap u v w
    rw [add_comm a,add_comm (extra a)]
    exact extra_positive_gap v u w

namespace Tree
variable {k : ℕ}
lemma spread_nine (hk : 9 ≤ k) :
    starVal k + 0.226 ≤ ((k:ℝ)+1)/4 := by
  have j : ((k:ℝ)/2-1)^2 ≤ 0.024*(1+2^k) := by
    have y : 9 ≤ k := by omega
    clear hk
    induction k, y using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have a : (9:ℝ) ≤ k := by exact_mod_cast hk
      rw [pow_succ (2:ℝ) k, Nat.cast_succ]
      nlinarith only [a,ih,sq_nonneg ((k:ℝ)-9)]
  have m : q k * ((k:ℝ)/2-1)^2 ≤ 0.024 := by
    rw [q,one_div,inv_mul_le_iff₀ (by positivity),mul_comm _ (0.024:ℝ)]; exact j
  change (1-q k)*((k:ℝ)/4)+gain (q k) (1-(k:ℝ)/2) + _ ≤ _
  unfold gain
  linarith only [m, sq_nonneg (q k*((k:ℝ)/2-1)), mul_nonneg (q_pos k).le
    (by positivity : 0 ≤ (k:ℝ))]

end Tree

set_option maxHeartbeats 4000000 in
lemma penalty_pos_gap {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : i ≤ j) :
    penalty (i+j) + starPartitionGap ≤ penalty i + penalty j := by
  unfold penalty starPartitionGap
  by_cases u : j < 9
  · interval_cases j <;> interval_cases i <;> norm_num [starVal,gain]
  linarith only [star_large (k:=i+j) (by omega),Tree.star_spread hi,Tree.spread_nine (k:=j) (by omega)]

lemma penalty_gap (i j : ℕ) : GapLE starPartitionGap (penalty (i+j)) (penalty i+penalty j) := by
  by_cases h : i=0
  · left; simp [h]
  by_cases g : j=0
  · left; simp [g]
  right
  rcases le_total i j with w|w
  · exact penalty_pos_gap (by omega) (by omega) w
  rw [add_comm i,add_comm (penalty i)]
  exact penalty_pos_gap (by omega) (by omega) w

lemma lower_join (n k m j : ℕ) :
    GapLE pathPartitionGap (lowerForest (n+m) (k+j)) (lowerForest n k + lowerForest m j) := by
  unfold lowerForest
  push_cast
  rw [show (n:ℤ)+m-2*(k+j) = (n-2*(k:ℤ)) + (m-2*(j:ℤ)) by ring]
  rcases extra_gap ((n:ℤ)-2*k) ((m:ℤ)-2*j) with e|e
  · left; rw [e]; ring
  right; linarith only [e]

lemma upper_join {n k m j : ℕ} (hn : k ≤ n) (hm : j ≤ m) :
    GapLE starPartitionGap (upperForest n k + upperForest m j) (upperForest (n+m) (k+j)) := by
  unfold upperForest
  rw [show n+m-(k+j) = (n-k)+(m-j) by omega,Nat.cast_add]
  rcases penalty_gap (n-k) (m-j) with e|e
  · left; rw [e]; ring
  right; linarith only [e]

/-- Sharp gaps for the optimal values subject to an arbitrary partition of the order.
The list contains the vertex counts, one per connected component. -/
theorem partition_gaps (L : List ℕ) (h : ∀ x ∈ L, 1 ≤ x) :
    L.length ≤ L.sum ∧
    GapLE pathPartitionGap (lowerForest L.sum L.length) (L.map pathVal).sum ∧
    GapLE starPartitionGap (L.map (fun n => starVal (n-1))).sum (upperForest L.sum L.length) := by
  induction L with
  | nil =>
    simp [GapLE,lowerForest,upperForest,extra]
  | cons n L ih =>
    have hn : 1 ≤ n := h n (by simp)
    obtain ⟨o,l,u⟩ := ih (fun x hx => h x (by simp [hx]))
    have a : GapLE pathPartitionGap (lowerForest n 1) (pathVal n) := .inl (lower_single hn)
    have b : GapLE starPartitionGap (starVal (n-1)) (upperForest n 1) := by
      left; rw [upper_formula le_rfl hn]; simp
    have sp : 0 ≤ pathPartitionGap := by norm_num [pathPartitionGap]
    have ss : 0 ≤ starPartitionGap := by norm_num [starPartitionGap]
    simp only [List.length_cons,List.sum_cons,List.map_cons]
    rw [Nat.add_comm L.length]
    exact ⟨by omega, (lower_join _ _ _ _).trans (a.add l sp) sp,
      (b.add u ss).trans (upper_join hn o) ss⟩

/-- Two paths of order four and two stars of order seven attain the partition gaps. -/
theorem partition_witness :
    lowerForest 8 2 + pathPartitionGap = pathVal 4 + pathVal 4 ∧
    starVal 6 + starVal 6 + starPartitionGap = upperForest 14 2 := by
  rw [lower_dense (by decide) (by decide),upper_formula (by decide) (by decide)]
  norm_num [pathVal,pathPartitionGap,chain,Jet.var,Jet.mean,Jet.mix,Jet.pair,Jet.atSize,
    starVal,gain,starPartitionGap]

end TV
