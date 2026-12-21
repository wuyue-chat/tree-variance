module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

/-! Polynomial estimates for a rooted hard-core calculation. -/

/-- The degree-six truncation of exp. All arguments below are purely algebraic. -/
def E (s : ℝ) := 1 + s + s^2/2 + s^3/6 + s^4/24 + s^5/120 + s^6/720

lemma E_pos {s : ℝ} (hs : 0 ≤ s) : 0 < E s := by unfold E; positivity

lemma E_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : E (x+y) ≤ E x * E y := by
  have h : E x * E y - E (x+y) =
      x^1 / 1 * (y^6 / 720) +
      x^2 / 2 * (y^5 / 120) +
      x^2 / 2 * (y^6 / 720) +
      x^3 / 6 * (y^4 / 24) +
      x^3 / 6 * (y^5 / 120) +
      x^3 / 6 * (y^6 / 720) +
      x^4 / 24 * (y^3 / 6) +
      x^4 / 24 * (y^4 / 24) +
      x^4 / 24 * (y^5 / 120) +
      x^4 / 24 * (y^6 / 720) +
      x^5 / 120 * (y^2 / 2) +
      x^5 / 120 * (y^3 / 6) +
      x^5 / 120 * (y^4 / 24) +
      x^5 / 120 * (y^5 / 120) +
      x^5 / 120 * (y^6 / 720) +
      x^6 / 720 * (y^1 / 1) +
      x^6 / 720 * (y^2 / 2) +
      x^6 / 720 * (y^3 / 6) +
      x^6 / 720 * (y^4 / 24) +
      x^6 / 720 * (y^5 / 120) +
      x^6 / 720 * (y^6 / 720) := by
    unfold E
    ring
  rw [← sub_nonneg, h]
  positivity

/-- The length charged by a child of occupancy probability p. -/
def len (p : ℝ) := p / (1 - p/2)

lemma len_pos {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) : 0 < len p :=
  div_pos hp (by linarith)

lemma len_id {p : ℝ} (hp : p ≤ 1/2) : len p * (1-p/2) = p :=
  div_mul_cancel₀ _ (by linarith)

lemma E_len {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) : E (len p) * (1-p) ≤ 1 := by
  let r := len p
  have hr : 0 < r := len_pos hp hp'
  have id : (1 + r/2) * (1-p) = 1 - r/2 := by
    have h : r * (1-p/2) = p := len_id hp'
    linarith
  have aux : E r * (1-r/2) ≤ 1+r/2 := by
    unfold E
    linarith only [show (0:ℝ) ≤ r^3/12 + r^4/24 + r^5/80 + r^6/360 + r^7/1440 by positivity]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+r/2)
  rw [mul_left_comm,id,mul_one]
  exact aux

lemma E_linear {s : ℝ} (hs : 0 ≤ s) : 10*s/3 ≤ 1 + E s := by
  unfold E
  linarith only [mul_nonneg hs (sq_nonneg (s-3/2)), sq_nonneg (s-65/48),
    show (0:ℝ) ≤ s^4/24 + s^5/120 + s^6/720 by positivity]

lemma E_reserve {s : ℝ} (hs : 0 ≤ s) :
    (8/5)*(s+4*(max (3*s/4-5/6) 0)^2) ≤ 1 + E s := by
  by_cases hz : 3*s/4-5/6 ≤ 0
  · rw [max_eq_right hz]
    linarith [E_linear hs]
  rw [max_eq_left (le_of_not_ge hz)]
  have h1 : 0 ≤ s-1 := by linarith
  rw [← sub_nonneg]
  by_cases hu : s ≤ 7/2
  · have h2 : 0 ≤ 7/2-s := by linarith
    have h : (1 + E s - ((8/5)*(s+4*((3*s/4-5/6))^2))) * (5/2)^6 =
        1493/720 * (s-1)^0 * (7/2-s)^6 +
        517/30 * (s-1)^1 * (7/2-s)^5 +
        7877/192 * (s-1)^2 * (7/2-s)^4 +
        643/16 * (s-1)^3 * (7/2-s)^3 +
        15133/768 * (s-1)^4 * (7/2-s)^2 +
        3473/320 * (s-1)^5 * (7/2-s)^1 +
        267677/46080 * (s-1)^6 * (7/2-s)^0 := by unfold E; ring
    apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < (5/2)^6 by norm_num)
    rw [h]
    positivity
  have h2 : 0 ≤ s-7/2 := by linarith
  have h : 1 + E s - ((8/5)*(s+4*((3*s/4-5/6))^2)) =
      267677/46080 * (s-7/2)^0 +
      7373/768 * (s-7/2)^1 +
      10767/1280 * (s-7/2)^2 +
      853/288 * (s-7/2)^3 +
      85/192 * (s-7/2)^4 +
      3/80 * (s-7/2)^5 +
      1/720 * (s-7/2)^6 := by unfold E; ring
  rw [h]
  positivity

lemma E_root {s : ℝ} (hs : 0 ≤ s) :
    s+10*(max (3*s/4-1) 0)^2 ≤ 1 + E s := by
  by_cases hz : 3*s/4-1 ≤ 0
  · rw [max_eq_right hz]
    linarith [E_linear hs]
  rw [max_eq_left (le_of_not_ge hz)]
  have h1 : 0 ≤ s-1 := by linarith
  rw [← sub_nonneg]
  by_cases hu : s ≤ 7/2
  · have h2 : 0 ≤ 7/2-s := by linarith
    have h : (1 + E s - (s+10*((3*s/4-1))^2)) * (5/2)^6 =
        1507/720 * (s-1)^0 * (7/2-s)^6 +
        1049/40 * (s-1)^1 * (7/2-s)^5 +
        14023/192 * (s-1)^2 * (7/2-s)^4 +
        11333/144 * (s-1)^3 * (7/2-s)^3 +
        8399/256 * (s-1)^4 * (7/2-s)^2 +
        4531/960 * (s-1)^5 * (7/2-s)^1 +
        94333/46080 * (s-1)^6 * (7/2-s)^0 := by unfold E; ring
    apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < (5/2)^6 by norm_num)
    rw [h]
    positivity
  have h2 : 0 ≤ s-7/2 := by linarith
  have h : 1 + E s - (s+10*((3*s/4-1))^2) =
      94333/46080 * (s-7/2)^0 +
      11617/3840 * (s-7/2)^1 +
      1635/256 * (s-7/2)^2 +
      853/288 * (s-7/2)^3 +
      85/192 * (s-7/2)^4 +
      3/80 * (s-7/2)^5 +
      1/720 * (s-7/2)^6 := by unfold E; ring
  rw [h]
  positivity

end TV
