module

public import TreeVariance.Path

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV


lemma damped {m : ℕ} (hm : 12 ≤ m) : (m:ℝ)^2 * |(-rho)^m| ≤ 1/400 := by
  rw [abs_pow,abs_neg,abs_of_pos rho_range.1]
  induction m, hm using Nat.le_induction with
  | base => exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ rho_range.1.le rho_range.2 12) (by positivity)) (by norm_num)
  | succ m hm ih =>
    have h : (12:ℝ) ≤ m := by exact_mod_cast hm
    have s : ((m:ℝ)+1)^2*rho ≤ (m:ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left rho_range.2 (sq_nonneg ((m:ℝ)+1)),
        h,sq_nonneg ((m:ℝ)-12)]
    rw [Nat.cast_succ,pow_succ rho m,mul_comm (rho^m),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right s (pow_nonneg rho_range.1.le _)).trans ih

lemma error_small {m : ℕ} (hm : 12 ≤ m) :
    let r := (-rho)^m
    |(m:ℝ)*r/(1-r)^2 * (2*slope*(1-r)-m/5)| ≤ 0.0006 := by
  let r := (-rho)^m
  have h : (12:ℝ) ≤ m := by exact_mod_cast hm
  have a : (m:ℝ)^2*|r| ≤ 1/400 := damped hm
  have hr : |r| ≤ 1/400 := by
    exact (le_mul_of_one_le_left (abs_nonneg r) (by nlinarith : (1:ℝ) ≤ (m:ℝ)^2)).trans a
  obtain ⟨h0,h1⟩ := abs_le.mp hr
  have hq : 0 < (1-r)^2 := by nlinarith
  have g : |2*slope*(1-r)-m/5| ≤ (m:ℝ)/5 := by
    rw [abs_le]
    constructor <;> nlinarith [slope_range.1,slope_range.2]
  change |(m:ℝ)*r/(1-r)^2 * (2*slope*(1-r)-m/5)| ≤ _
  rw [abs_mul,abs_div,abs_of_pos hq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ))]
  apply le_trans (mul_le_mul_of_nonneg_left g (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ hq]
  nlinarith only [a,h1,sq_nonneg r]

def lower (n : ℕ) : ℝ :=
  if n = 1 then 0.16055 else if n = 2 then 0.04333 else if n = 3 then 0.1316
  else if n = 4 then 0.0797 else if n = 5 then 0.1089 else if n = 6 then 0.0937 else 0.0976

def cap (n : ℕ) : ℝ :=
  if n ≤ 3 then 0.161 else if n ≤ 5 then 0.1091 else if n ≤ 7 then 0.1015 else 0.0997

theorem path_bounds {n : ℕ} (hn : 1 ≤ n) :
    lower n ≤ pathVal n - slope*n ∧ pathVal n - slope*n ≤ cap n := by
  by_cases h : n < 10
  · interval_cases n <;>
      norm_num [lower,cap,pathVal,chain,Jet.var,Jet.mean,Jet.atSize,Jet.mix,Jet.pair] <;>
      constructor <;> linarith only [slope_range.1,slope_range.2]
  have e := abs_le.mp (error_small (m:=n+2) (by omega))
  have l : lower n = 0.0976 := by unfold lower; split_ifs <;> first | omega | rfl
  have u : cap n = 0.0997 := by unfold cap; split_ifs <;> first | omega | rfl
  rw [path_formula,l,u]
  constructor <;> linarith only [e.1,e.2,slope_range.1,slope_range.2]


/-- The gap at the subdivided claw on seven vertices. -/
def pathGap : ℝ := 3239/1416100
def goal (n : ℕ) := pathVal n - slope*n + pathGap

lemma goal_small {n : ℕ} (h : 4 ≤ n) : goal n ≤ 0.112 := by
  have u : cap n ≤ 0.1091 := by unfold cap; split_ifs <;> first | omega | norm_num
  unfold goal pathGap
  linarith only [u,(path_bounds (show 1 ≤ n by omega)).2]

lemma goal_big {n : ℕ} (h : 8 ≤ n) : goal n ≤ 0.1021 := by
  have u : cap n ≤ 0.0997 := by unfold cap; split_ifs <;> first | omega | norm_num
  unfold goal pathGap
  linarith only [u,(path_bounds (show 1 ≤ n by omega)).2]

end TV
