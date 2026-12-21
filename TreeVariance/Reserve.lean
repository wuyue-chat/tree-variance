module

public import TreeVariance.Scalar

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

variable {a b c d x y p s z B N H : ℝ}

/-- The portion of the mean response not covered by three quarters of the length. -/
def excess (p a : ℝ) := max (a - 3*len p/4) 0
def loss (a : ℝ) := max (-a) 0

def fee (p a : ℝ) :=
  excess p a ^ 2 / len p + loss a / 2 + (3/5) * (loss a ^ 2 / len p)

lemma fee_nonneg (hp : 0 < p) (hu : p ≤ 1/2) (a : ℝ) : 0 ≤ fee p a := by
  have hl := len_pos hp hu
  have hn : 0 ≤ loss a := le_max_right _ _
  unfold fee
  positivity

lemma sq_join (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x^2 ≤ a*b) (hy : y^2 ≤ c*d) : (x+y)^2 ≤ (a+c)*(b+d) := by
  have h : (2*x*y)^2 ≤ (a*d+c*b)^2 := by
    have g := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha hb)
    nlinarith only [g,sq_nonneg (a*d-c*b)]
  have m : 2*x*y ≤ a*d+c*b := by
    by_contra! h'
    exact (pow_lt_pow_left₀ h' (by positivity) (by norm_num : 2 ≠ 0)).not_ge h
  linarith only [m,hx,hy]

/-- Aggregate estimates for any list of children. The final two fields
are Cauchy bounds on the negative part and the positive excess. -/
structure Pool (s z B N H : ℝ) : Prop where
  len0 : 0 ≤ s
  n0 : 0 ≤ N
  h0 : 0 ≤ H
  pay : 0 ≤ B-N/2
  lower : -N ≤ z
  upper : z ≤ 3*s/4 + H
  negsq : N^2 ≤ s*((B-N/2)*(5/3))
  possq : H^2 ≤ s*B

namespace Pool

lemma cost (h : Pool s z B N H) : 0 ≤ B := by linarith [h.pay,h.n0]

lemma nil : Pool 0 0 0 0 0 := by constructor <;> norm_num

lemma single (hp : 0 < p) (hu : p ≤ 1/2) (a : ℝ) :
    Pool (len p) a (fee p a) (loss a) (excess p a) := by
  have hl := len_pos hp hu
  have hn : 0 ≤ loss a := le_max_right _ _
  have ep : 0 ≤ excess p a := le_max_right _ _
  refine ⟨hl.le,hn,ep,?_,?_,?_,?_,?_⟩
  · unfold fee
    linarith [show 0 ≤ excess p a ^ 2 / len p by positivity,
      show 0 ≤ loss a ^ 2 / len p by positivity]
  · exact neg_le.mp (le_max_left _ _)
  · linarith [show a-3*len p/4 ≤ excess p a from le_max_left _ _]
  · unfold fee
    field_simp
    nlinarith only [sq_nonneg (excess p a)]
  · unfold fee
    field_simp
    nlinarith [mul_nonneg hl.le hn]

lemma join {s' z' B' N' H' : ℝ} (h : Pool s z B N H) (h' : Pool s' z' B' N' H') :
    Pool (s+s') (z+z') (B+B') (N+N') (H+H') := by
  refine ⟨add_nonneg h.len0 h'.len0,add_nonneg h.n0 h'.n0,add_nonneg h.h0 h'.h0,
    by linarith [h.pay,h'.pay],by linarith [h.lower,h'.lower],by linarith [h.upper,h'.upper],
    ?_,sq_join h.len0 h.cost h'.len0 h'.cost h.possq h'.possq⟩
  rw [show (B+B'-(N+N')/2)*(5/3) = (B-N/2)*(5/3)+(B'-N'/2)*(5/3) by ring]
  exact sq_join h.len0 (mul_nonneg h.pay (by norm_num)) h'.len0
    (mul_nonneg h'.pay (by norm_num)) h.negsq h'.negsq

lemma pay_neg (h : Pool s z B N H) (hp : 0 < p) (hu : p*(1+E s) ≤ 1) :
    N/2 + 2*p*N^2 ≤ B := by
  have hs : 10*p*s/3 ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left (E_linear h.len0) hp.le,hu]
  linarith only [mul_le_mul_of_nonneg_left h.negsq hp.le,
    mul_le_mul_of_nonneg_right hs h.pay]

lemma pay_pos (h : Pool s z B N H) (hp : 0 < p) (hu : p*(1+E s) ≤ 1)
    (hx : 0 ≤ x) (hy : x ≤ z - 1) :
    (8/5) * p * (x+1/6)^2 ≤ 1/4 + B := by
  let g := max (3*s/4-5/6) 0
  have he : x + 1/6 ≤ g+H := by
    linarith only [hy,h.upper,show 3*s/4-5/6 ≤ g from le_max_left _ _]
  have hc : (x+1/6)^2 ≤ (4*g^2+s)*(1/4+B) :=
    (pow_le_pow_left₀ (by positivity) he _).trans
      (sq_join (by positivity) (by norm_num) h.len0 h.cost (by linarith) h.possq)
  have hb : (8/5)*p*(4*g^2+s) ≤ 1 := by
    have hh : (8/5)*(s+4*g^2) ≤ 1+E s := E_reserve h.len0
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,hu]
  have b0 := h.cost
  linarith only [mul_le_mul_of_nonneg_left hc hp.le,
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1/4+B)]

lemma pay_root (h : Pool s z B N H) (hp : 0 < p) (hu : p*(1+E s) ≤ 1)
    (hx : 0 ≤ x) (hy : x ≤ z - 1) : p*x^2 ≤ 1/10 + B := by
  let g := max (3*s/4-1) 0
  have he : x ≤ g+H := by linarith only [hy,h.upper,show 3*s/4-1 ≤ g from le_max_left _ _]
  have hc : x^2 ≤ (10*g^2+s)*(1/10+B) :=
    (pow_le_pow_left₀ hx he _).trans
      (sq_join (by positivity) (by norm_num) h.len0 h.cost (by linarith) h.possq)
  have hb : p*(10*g^2+s) ≤ 1 := by
    have hh : s+10*g^2 ≤ 1+E s := E_root h.len0
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,hu]
  have b0 := h.cost
  linarith only [mul_le_mul_of_nonneg_left hc hp.le,
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1/10+B)]

end Pool

end TV
