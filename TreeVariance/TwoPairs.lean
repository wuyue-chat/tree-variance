module

public import TreeVariance.Costs

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Tree

variable {t u : Tree} {P : ℝ}

lemma self_response (t : Tree) :
    (1-t.p)*t.a^2 = t.p*(t.A + slope - val (C t.p) t.children) := by
  rw [A_eq,a]; ring

lemma Sound.tiny_p (h : t.Sound) (e : t.p < 1/5) : 0.0937 ≤ t.A ∧ 0.0405 ≤ t.D := by
  refine ⟨?_,h.many (small_p e)⟩
  have n := t.size_pos
  rcases (show t.size=1 ∨ t.size=2 ∨ t.size=3 ∨ t.size=4 ∨ 5 ≤ t.size by omega)
      with a|a|a|a|a
  · rw [(size_one t).mp a,p_leaf] at e; norm_num at e
  · rw [size_two.mp a,edge_p] at e; norm_num at e
  · linarith [(three_data a).1]
  · linarith [(four_data a).2.2.2 (by linarith)]
  · exact A_five h.2 a

lemma Sound.response (h : t.Sound) (n : 5 ≤ t.size) : t.a^2 ≤ t.A+0.023 := by
  have hA := A_five h.2 n
  have s := t.size_eq
  have hs := t.self_response
  have hp := t.p_pos
  have hq := t.p_half
  have aux (x : ℝ) (c : ℝ) (u : t.p ≤ x)
      (v : c ≤ val (C t.p) t.children) (j : 0 ≤ t.A+0.08945-c)
      (k : x*(t.A+0.08945-c) ≤ (1-x)*(t.A+0.023)) :
      t.a^2 ≤ t.A+0.023 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-t.p)
    rw [hs]
    exact (mul_le_mul_of_nonneg_left (by linarith [slope_range.2] :
       t.A+slope-val (C t.p) t.children ≤ t.A+0.08945-c) hp.le).trans
      ((mul_le_mul_of_nonneg_right u j).trans (k.trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith))))
  match e : t.children with
  | [] => rw [e,order_nil] at s; omega
  | [v] =>
    have o := h.1.branch (show v ∈ t.children by simp [e])
    rw [e,order_cons,order_nil] at s
    rcases le_or_gt t.p (4/9) with a|a
    · apply aux _ 0.055 a
      · simpa [e] using (o.long (by omega)).1
      · linarith
      · linarith
    have k : v.p < 1/5 := by
      by_contra! bad
      nlinarith only [a,hq,bad,o.rel]
    have d := o.ok.tiny_p k
    apply aux _ 0.0671 hq
    · rw [e,val_cons,val_nil,add_zero]
      linarith [C_mono o d.1 d.2]
    · linarith
    · linarith
  | _::_::_ =>
    have x := val_floor (l:=t.children) (b:=0.04333) (f:=C t.p)
      fun _ m => (h.1.branch m).any
    have j : 2 ≤ (t.children.length:ℝ) := by exact_mod_cast
      (show 2 ≤ t.children.length by rw [e]; simp)
    apply aux _ 0.08666 hq <;> linarith

lemma Branch.tangent {a b k : ℝ} (h : Branch t P) (n : 5 ≤ t.size)
    (hu : P ≤ 4/13) (ha : a ≤ t.A) (hb : b ≤ t.D)
    (hk₀ : 1/3 ≤ k) (hk₁ : k ≤ 2/3) (hk : 0.343+1.5*(a-0.0937) ≤ k) :
    (1-P)*a+P*b + P*(1-P)*(2/3-k)^2 ≤ C P t + P*(1-P)*(2/3-t.a)^2 := by
  have hp := h.pos
  have ga := A_five h.ok.2 n
  have r : t.a-k ≤ (3/2)*(t.A-a) := by
    nlinarith only [sq_nonneg (t.a-0.343),h.ok.response n,ga,hk]
  have u : 0 ≤ P*(1-P) := mul_nonneg hp.le (by linarith)
  have w := mul_le_mul_of_nonneg_left r (mul_nonneg u (sub_nonneg.mpr hk₁))
  have bnd : P*(1-P)*(2/3-k) ≤ 1/4*(1/3) :=
    mul_le_mul (by nlinarith [sq_nonneg (P-1/2)]) (by linarith) (by linarith) (by norm_num)
  have f := mul_le_mul_of_nonneg_right bnd (sub_nonneg.mpr ha)
  unfold C
  linarith only [ha,w,f,mul_nonneg hp.le (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 3/4-P by linarith),
    mul_nonneg u (sq_nonneg (t.a-k))]

lemma two_pairs (h : Branch t P) (n : 3 ≤ t.size) (hl : 2/11 ≤ P) (hu : P ≤ 4/13) :
    0.19155 ≤ 2*C P edge+C P t+P*(1-P)*(2/3-t.a)^2 := by
  have w : 0 ≤ P*(1-P) := mul_nonneg h.pos.le (by linarith)
  have y := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  rw [edge_C]
  rcases (show t.size=3 ∨ t.size=4 ∨ 5 ≤ t.size by omega) with e|e|e
  · have j := three_data e
    have m := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3-0.343)
      (by linarith [j.2.2.1] : 2/3-0.343 ≤ 2/3-t.a) 2
    linarith only [C_mono h j.1 j.2.1,slope_range.2,hl,hu,y,mul_le_mul_of_nonneg_left m w]
  · have j := four_data e
    rcases j.2.2.1 with l|l
    · have m := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3-1/4)
        (by linarith : 2/3-1/4 ≤ 2/3-t.a) 2
      linarith only [C_mono h j.1 j.2.1,slope_range.2,hl,hu,y,mul_le_mul_of_nonneg_left m w]
    linarith only [C_mono h l j.2.1,hu,slope_range.2,mul_nonneg w (sq_nonneg (2/3-t.a))]
  rcases e.eq_or_lt with r|r
  · have a : 0.1089 ≤ t.A := by simpa [lower,← r] using h.ok.2
    have x := h.tangent e hu a (h.ok.deletion e).1 (k:=0.367)
      (by norm_num) (by norm_num) (by norm_num)
    linarith only [x,slope_range.2,hl,hu,y]
  rcases (show 6 ≤ t.size by omega).eq_or_lt with f|f
  · have x := h.tangent e hu (A_five h.ok.2 e) (h.ok.six f.symm) (k:=0.343)
      (by norm_num) (by norm_num) (by norm_num)
    linarith only [x,slope_range.2,hl,hu,y]
  have x := h.tangent e hu (A_seven h.ok.2 f) ((h.ok.deletion e).2.1 r) (k:=0.35)
    (by norm_num) (by norm_num) (by norm_num)
  linarith only [x,slope_range.2,hl,hu,y]

end Tree
end TV
