module

public import TreeVariance.Witness

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV


/-! The forest comparison depends on the number of vertices and components.
Use the excess vertex count over a union of disjoint edges. -/

def H (n : ℕ) := pathVal n - slope*n

def extra (d : ℤ) : ℝ :=
  if d ≤ 0 then (-d:ℤ)*(H 1-H 2) else H (d.toNat+2) - H 2

def penalty (e : ℕ) := ((e:ℝ)+1)/4 - starVal e

def lowerForest (n k : ℕ) := slope*n + k*H 2 + extra ((n:ℤ) - 2*k)
def upperForest (n k : ℕ) := (n:ℝ)/4 - penalty (n-k)

lemma H_one : H 1 = 1/4-slope := by
  norm_num [H,pathVal,chain,Jet.var,Jet.mean,Jet.mix,Jet.atSize]

lemma H_two : H 2 = 2/9 - 2*slope := by
  norm_num [H,pathVal,chain,Jet.var,Jet.mean,Jet.mix,Jet.pair,Jet.atSize]
  ring

lemma one_loss : 0.117 < H 1-H 2 := by rw [H_one,H_two]; linarith [slope_range.1]

lemma H_bound {n : ℕ} (h : 3 ≤ n) :
    0.036 ≤ H n-H 2 ∧ H n-H 2 ≤ 0.089 ∧ (4 ≤ n → H n-H 2 ≤ 0.066) := by
  have l := path_bounds (show 1 ≤ n by omega)
  have lo : 0.0797 ≤ lower n := by
    unfold lower; split_ifs <;> first | omega | norm_num
  have m : H n ≤ 0.1317 := by
    rcases h.eq_or_lt with rfl|a
    · norm_num [H,pathVal,chain,Jet.var,Jet.mean,Jet.mix,Jet.pair,Jet.atSize]
      linarith [slope_range.1]
    have b : cap n ≤ 0.1091 := by
      unfold cap; split_ifs <;> first | omega | norm_num
    exact l.2.trans (by linarith)
  have r : 0.0797 ≤ H n := lo.trans l.1
  rw [H_two]
  refine ⟨by linarith [slope_range.1],by linarith [slope_range.2],?_⟩
  intro q
  have u : cap n ≤ 0.1091 := by
    unfold cap; split_ifs <;> first | omega | norm_num
  unfold H
  linarith [l.2,slope_range.2]

lemma extra_up {d : ℤ} (hd : 0 < d) :
    0.036 ≤ extra d ∧ extra d ≤ 0.089 ∧ (2 ≤ d → extra d ≤ 0.066) := by
  rw [extra,ite_eq_right hd.not_ge]
  obtain ⟨a,b,c⟩ := H_bound (n:=d.toNat+2) (by omega)
  exact ⟨a,b,fun _ => c (by omega)⟩

@[simp] lemma penalty_zero : penalty 0 = 0 := by norm_num [penalty,starVal,gain]

lemma lower_sparse {n k : ℕ} (hk : k ≤ n) (hn : n ≤ 2*k) :
    lowerForest n k = ((2*k-n:ℕ):ℝ)/4+((n-k:ℕ):ℝ)*(2/9) := by
  rw [lowerForest,extra,ite_eq_left (by omega),H_one,H_two]
  rw [Nat.cast_sub hn,Nat.cast_sub hk]
  push_cast
  ring

lemma lower_dense {n k : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    lowerForest n k = ((k-1:ℕ):ℝ)*(2/9)+pathVal (n-2*k+2) := by
  have e : extra ((n:ℤ)-2*k) = H (n-2*k+2)-H 2 := by
    by_cases a : n=2*k
    · rw [a,show (((2*k:ℕ):ℤ)-2*k)=0 by omega]; simp [extra]
    rw [extra,ite_eq_right (by omega),show ((n:ℤ)-2*k).toNat = n-2*k by omega]
  rw [lowerForest,e,H_two,H,Nat.cast_sub hk,Nat.cast_add,Nat.cast_sub hn]
  push_cast
  ring

lemma lower_single {n : ℕ} (hn : 1 ≤ n) : lowerForest n 1 = pathVal n := by
  rcases hn.eq_or_lt with rfl|a
  · norm_num [lowerForest,extra,H,pathVal,chain,Jet.mix,Jet.atSize,Jet.pair,Jet.var,Jet.mean]
  rw [lower_dense le_rfl (by omega),show n-2*1+2=n by omega]
  simp

lemma upper_formula {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    upperForest n k = ((k-1:ℕ):ℝ)/4+starVal (n-k) := by
  rw [upperForest,penalty,Nat.cast_sub hn,Nat.cast_sub hk]
  push_cast
  ring
end TV
