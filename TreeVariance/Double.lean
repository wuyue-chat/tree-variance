module

public import TreeVariance.Shapes

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV


/-- Observed at the 13-vertex tree with two five-leaf stars at distance two. -/
def starGap : ℝ := 13416563815200 / 74942973755521

namespace Tree

variable {t u : Tree} {k l : ℕ}

lemma attach_val (k : ℕ) (u : Tree) :
    ((center k).graft u).V =
      let p : ℝ := (1-u.p)/(1-u.p+2^k)
      (1-p)*(k/4+u.V) + p*u.V₀ + gain p (1-k/2-u.a) := by
  rw [var_eq,attach_p,V₀_graft,V₁_graft,d_graft,
    (parameters k).2.1,(parameters k).2.2.1,(parameters k).2.2.2,zero_add]
  rfl

lemma tail {k : ℕ} (hk : 10 ≤ k) (x : ℝ) (h : -0.1 ≤ x) (g : x ≤ 0.55) :
    ((k:ℝ)/2+x-1)^2 ≤ 0.025*2^k := by
  have m : (10:ℝ) ≤ k := by exact_mod_cast hk
  have w : (k:ℝ)^2/4 ≤ 0.025*2^k := by
    clear m
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have f : (10:ℝ) ≤ k := by exact_mod_cast hk
      rw [pow_succ (2:ℝ) k,Nat.cast_succ]
      nlinarith only [ih,f,sq_nonneg ((k:ℝ)-10)]
  have j := pow_le_pow_left₀ (by linarith : 0 ≤ (k:ℝ)/2+x-1)
    (by linarith : (k:ℝ)/2+x-1 ≤ k/2) 2
  linarith

lemma Light.response (h : t.Light) : -0.1 ≤ t.a ∧ t.a ≤ 0.55 := by
  cases h with
  | hub _ hk => exact ⟨(center_a hk).1,by linarith [(center_a hk).2]⟩
  | tip _ hk =>
    have j := outer_params hk
    exact ⟨by linarith [j.2.1],j.2.2.1⟩

lemma long_side (hk : 10 ≤ k) (h : t.Light) :
    ((center k).graft t).V + starGap ≤ starVal (k+t.size) := by
  let p : ℝ := (1-t.p)/(1-t.p+2^k)
  have a : 0 < 1-t.p := by linarith [t.p_half]
  have b : p ≤ 1/(2:ℝ)^k := by
    unfold p
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [a,mul_pos t.p_pos (by positivity : (0:ℝ)<2^k)]
  have m : 0 < p := by unfold p; positivity
  have n : 0 < 1-p := by
    unfold p
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith [show (0:ℝ)<2^k by positivity]
  have cp := tail hk t.a h.response.1 h.response.2
  have v : gain p (1-k/2-t.a) ≤ 0.025 := by
    have e : p * (1-k/2-t.a)^2 ≤ 0.025 := by
      apply (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans
      rw [one_div,inv_mul_le_iff₀ (by positivity)]
      linarith
    unfold gain
    linarith only [e,sq_nonneg (p*(1-k/2-t.a))]
  have d := star_large (by omega : 4 ≤ k+t.size)
  rw [Nat.cast_add] at d
  rw [attach_val]
  change (1-p)*((k:ℝ)/4+t.V)+p*t.V₀+gain p (1-k/2-t.a)+starGap ≤ _
  unfold starGap
  linarith only [mul_le_mul_of_nonneg_left h.spread.1 n.le,
    mul_le_mul_of_nonneg_left h.spread.2 m.le,d,v,mul_nonneg m.le (Nat.cast_nonneg (α:=ℝ) k)]

lemma center_flip (k l : ℕ) :
    ((center k).graft (center l)).V = ((center l).graft (center k)).V := by
  rw [V,V,law_graft,law_graft,Split.turn]

lemma outer_flip (k l : ℕ) :
    ((center k).graft (outer l)).V = ((center l).graft (outer k)).V := by
  rw [outer,outer,V,V,law_graft,law_graft,law_graft,law_graft,Split.turn,
    Split.exchange,Split.turn]

def Hval (k l : ℕ) : ℝ :=
  let p := (1-q l)/(1-q l+2^k)
  (1-p)*(k/4+starVal l) + p*(l/4) + gain p (1-k/2-q l*(1-l/2))

def Jval (k l : ℕ) : ℝ :=
  let q' := (1-q l)/(1-q l+1)
  let p := (1-q')/(1-q'+2^k)
  (1-p)*(k/4+starVal (l+1)) + p*starVal l + gain p (1-k/2-q'*(1-q l*(1-l/2)))

lemma H_eq (k l : ℕ) : ((center k).graft (center l)).V = Hval k l := by
  rw [attach_val,a,(parameters l).1,(parameters l).2.1,(parameters l).2.2.1,center_V]
  rfl

lemma J_eq (k l : ℕ) : ((center k).graft (outer l)).V = Jval k l := by
  have m : (outer l).p = (1-q l)/(1-q l+1) := by
    simpa only [center,outer,(parameters l).1,pow_zero] using attach_p 0 (center l)
  have d : (outer l).d = 1-q l*(1-l/2) := by
    rw [outer,d_graft,d_leaf,a,(parameters l).1,(parameters l).2.1]
  rw [attach_val,outer_V,outer_V₀,a,m,d]
  rfl

end Tree
end TV
