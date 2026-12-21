module

public import TreeVariance.Reserve

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

variable {p d s z B N H : ℝ}

def gain (p d : ℝ) := p*(1-p)*d^2
def charge (p d : ℝ) := gain p d + fee p (p*d)

lemma fee_pos_side (hp : 0 < p) (hu : p ≤ 1/2) (hd : 0 ≤ d)
    (hn : 0 ≤ N) (h : d ≤ 1 + N) :
    fee p (p*d) ≤ p * (N + (1-2*p)/3)^2 := by
  have hl := len_pos hp hu
  have he : p ≤ len p := by nlinarith only [len_id hu,mul_nonneg hl.le hp.le]
  have h1 : 0 ≤ 1-2*p := by linarith
  have ex : excess p (p*d) ≤ p * (N + (1-2*p)/3) := by
    apply max_le _ (by positivity)
    have eq : p*d ≤ p*(1+N) := mul_le_mul_of_nonneg_left h hp.le
    have hh : p - 3*len p/4 ≤ p*((1-2*p)/3) := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-p/2)
      linarith only [len_id hu, mul_nonneg hp.le (sq_nonneg (1-2*p))]
    linarith
  rw [fee,loss,max_eq_right (neg_nonpos.mpr (mul_nonneg hp.le hd))]
  simp only [zero_div,show (0:ℝ)^2=0 by norm_num,mul_zero,add_zero]
  rw [div_le_iff₀ hl]
  have f : 0 ≤ excess p (p*d) := le_max_right _ _
  exact (pow_le_pow_left₀ f ex 2).trans (by
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ p*(N+(1-2*p)/3)^2)])

lemma charge_pos (hp : 0 < p) (hu : p ≤ 1/2) (hd : 0 ≤ d)
    (hn : 0 ≤ N) (h : d ≤ 1 + N) :
    charge p d ≤ 1/4 + (N/2 + 2*p*N^2) := by
  have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h 2)
    (mul_nonneg hp.le (by linarith : 0 ≤ 1-p))
  unfold charge gain
  linarith only [m,fee_pos_side hp hu hd hn h,sq_nonneg (p*N-(1-2*p)/3),
    mul_nonneg (show 0 ≤ 5/4-p by linarith) (sq_nonneg (1-2*p)),
    mul_nonneg hn (sq_nonneg (1-2*p))]

lemma charge_neg (hp : 0 < p) (hu : p ≤ 1/2) (hd : d ≤ 0) :
    charge p d ≤ p * ((8/5)*(-d)^2 + (-d)/2) := by
  have hl := len_pos hp hu
  have he : p ≤ len p := by nlinarith only [len_id hu,mul_nonneg hl.le hp.le]
  have hx : p*d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le hd
  have h : (-(p*d))^2 / len p ≤ p*d^2 := by
    rw [div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ p*d^2)]
  rw [charge,fee,loss,max_eq_left (neg_nonneg.mpr hx),excess,
    max_eq_right (show p*d-3*len p/4 ≤ 0 by linarith)]
  simp only [gain,zero_div,show (0:ℝ)^2=0 by norm_num]
  linarith only [h,sq_nonneg (p*d)]

theorem local_estimate (h : Pool s z B N H) (hp : 0 < p)
    (hu : p ≤ 1/2) (hv : p*(1+E s) ≤ 1) : charge p (1-z) ≤ 1/4+B := by
  rcases le_total 0 (1-z) with hd|hd
  · exact (charge_pos hp hu hd h.n0 (by linarith [h.lower])).trans
      (by linarith [h.pay_neg hp hv])
  apply (charge_neg hp hu hd).trans
  have e := h.pay_pos hp hv (neg_nonneg.mpr hd) (by linarith)
  linarith only [e,hp,mul_nonneg hp.le (neg_nonneg.mpr hd)]

theorem support_estimate (h : Pool s z B N H) (hp : 0 < p)
    (hu : p ≤ 1/2) (hv : p*(1+E s) ≤ 1) (hl : 1/2-N ≤ z) :
    gain p (1-z) ≤ 1/10+B := by
  unfold gain
  rcases le_total 0 (1-z) with hd|hd
  · have h0 := h.n0
    have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (by linarith : 1-z ≤ 1/2+N) 2)
      (mul_nonneg hp.le (by linarith : 0 ≤ 1-p))
    linarith only [m,h.pay_neg hp hv, sq_nonneg (1-2*p),mul_nonneg h0 (sq_nonneg (1-2*p)),
      sq_nonneg (p*N),mul_nonneg hp.le (sq_nonneg N),h0]
  have e := h.pay_root hp hv (neg_nonneg.mpr hd) (by linarith)
  linarith only [e,sq_nonneg (p*(1-z))]

end TV
