module

public import TreeVariance.Moments
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV


/-- Counting moments on the n-vertex path. The initial cases also include n=0. -/
def chain : ℕ → Jet
  | 0 => Jet.atSize 0
  | 1 => (Jet.atSize 0).mix (Jet.atSize 1)
  | n+2 => (chain (n+1)).mix ((Jet.atSize 1).pair (chain n))

def pathVal (n : ℕ) : ℝ := (chain n).var

def g : ℝ := Real.sqrt 5
def slope : ℝ := g/25

lemma g_sq : g^2 = 5 := Real.sq_sqrt (by norm_num)

lemma g_range : 2.236067 < g ∧ g < 2.236068 := by
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  constructor
  · by_contra! h
    linarith only [pow_le_pow_left₀ hg h 2,g_sq]
  · by_contra! h
    linarith only [pow_le_pow_left₀ (by norm_num) h 2,g_sq]

lemma slope_range : 0.0894426 < slope ∧ slope < 0.0894428 := by
  unfold slope
  constructor <;> linarith [g_range.1,g_range.2]

/-- A jet with mass z, first normalized moment u and second cumulant v. -/
def packet (z u v : ℝ) : Jet := ⟨z,z*u,z*(v+u^2)⟩

def wave (s : ℝ) (m : ℕ) :=
  packet (((1+s)/2)^m) (m*((5-s)/10) - 2/5) (m*(s/25) - 2/25)

lemma packet_rec {L a b : ℝ} (u v z : ℝ)
    (h : L^2 = L+1) (j : (L+2)*a=1) (k : (3*L+4)*a^2+(L+2)*b=1) :
    packet (z*L^2) (u+2*a) (v+2*b) =
    (packet (z*L) (u+a) (v+b)).mix ((Jet.atSize 1).pair (packet z u v)) := by
  ext <;> simp only [packet,Jet.atSize,Jet.mix,Jet.pair,Nat.cast_one]
  · linear_combination z * h
  · linear_combination z*(u+2*a)*h + z*j
  · linear_combination z*(v+2*b+(u+2*a)^2)*h + 2*u*z*j + z*k

lemma wave_rec {s : ℝ} (hs : s^2 = 5) (n : ℕ) :
    wave s (n+2) = (wave s (n+1)).mix ((Jet.atSize 1).pair (wave s n)) := by
  have h : ((1+s)/2)^2 = (1+s)/2+1 := by linarith
  have j : ((1+s)/2+2)*((5-s)/10)=1 := by linarith
  have k : (3*((1+s)/2)+4)*((5-s)/10)^2+((1+s)/2+2)*(s/25)=1 := by
    linear_combination (3*s - 15)/200 * hs
  unfold wave
  rw [pow_add,pow_succ _ n]
  push_cast
  convert packet_rec ((n:ℝ)*((5-s)/10)-2/5) ((n:ℝ)*(s/25)-2/25)
    (((1+s)/2)^n) h j k using 2 <;> ring_nf

def diff (x y : Jet) : Jet := ⟨(x.z-y.z)/g,(x.m-y.m)/g,(x.h-y.h)/g⟩
def fib (n : ℕ) := diff (wave g n) (wave (-g) n)
lemma fib_rec (n : ℕ) :
    fib (n+2) = (fib (n+1)).mix ((Jet.atSize 1).pair (fib n)) := by
  unfold fib
  rw [wave_rec g_sq, wave_rec (by rw [neg_sq,g_sq] : (-g)^2 = 5)]
  ext <;> simp only [diff,Jet.mix,Jet.pair] <;> ring

lemma fib_zero : fib 0 = ⟨0,0,0⟩ := by
  ext <;> simp [fib,diff,wave,packet]

lemma fib_one : fib 1 = Jet.atSize 0 := by
  have gp : 0 < g := by linarith [g_range.1]
  ext <;> simp only [fib,diff,wave,packet,Jet.atSize,pow_one,Nat.cast_zero,Nat.cast_one] <;>
    rw [div_eq_iff gp.ne']
  · ring
  · ring
  · linear_combination g/100 * g_sq

lemma chain_closed (n : ℕ) : chain n = fib (n+2) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [fib_rec,fib_one,fib_zero]; ext <;> norm_num [chain,Jet.mix,Jet.atSize,Jet.pair]
  | one =>
    rw [fib_rec,show 1+1=0+2 by rfl,fib_rec,fib_one,fib_zero]
    ext <;> norm_num [chain,Jet.mix,Jet.atSize,Jet.pair]
  | more n ih jh => rw [chain,ih,jh,fib_rec (n+2)]


def rho : ℝ := (3-g)/2

lemma rho_range : 0 < rho ∧ rho ≤ 2/5 := by
  unfold rho
  constructor <;> linarith [g_range.1,g_range.2]

lemma diff_var {z r : ℝ} (hz : 0 < z) (hr : r < 1) (u v w b : ℝ) :
    (diff (packet z u v) (packet (r*z) w b)).var =
      v + (v-b)*r/(1-r) - (u-w)^2*r/(1-r)^2 := by
  have gp : 0 < g := by linarith [g_range.1]
  have rp : 0 < 1-r := by linarith
  have t : 0 < z-r*z := by nlinarith only [mul_pos rp hz]
  simp only [Jet.var,Jet.mean,diff,packet]
  field_simp
  ring

theorem path_formula (n : ℕ) :
    let m := n+2
    let r := (-rho)^m
    pathVal n - slope*n =
      2*slope - 2/25 + (m:ℝ)*r/(1-r)^2 * (2*slope*(1-r)-m/5) := by
  let m := n+2
  let r := (-rho)^m
  have gp : 0 < g := by linarith [g_range.1]
  have hr : r < 1 := by
    apply lt_of_le_of_lt (le_abs_self _)
    unfold r
    rw [abs_pow,abs_neg,abs_of_pos rho_range.1]
    exact pow_lt_one₀ rho_range.1.le (by linarith [rho_range.2]) (by unfold m; omega)
  have e : (1+ -g)/2 = -rho*((1+g)/2) := by unfold rho; linarith [g_sq]
  dsimp only
  rw [pathVal,chain_closed]
  unfold fib wave
  rw [e,mul_pow,diff_var (by positivity) hr]
  have sq : (((m:ℝ)*((5-g)/10)-2/5) - ((m:ℝ)*((5- -g)/10)-2/5))^2 = (m:ℝ)^2/5 := by
    linear_combination (m:ℝ)^2/25 * g_sq
  change _ + _ - _ * r / _ - _ = _
  rw [sq]
  have rp : 0 < 1-r := by linarith
  have em : (m:ℝ) = n + 2 := by unfold m; push_cast; rfl
  change _ = 2*slope - 2/25 + (m:ℝ)*r/(1-r)^2 * (2*slope*(1-r)-m/5)
  unfold slope
  field_simp
  rw [em]
  ring

end TV
