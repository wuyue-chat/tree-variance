module

public import TreeVariance.Local
public import TreeVariance.Moments

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

/-- The variance on a star with k leaves and one centre. -/
def starVal (k : ℕ) : ℝ :=
  let p : ℝ := 1 / (1 + 2^k)
  (1-p)*(k/4) + gain p (1-k/2)

lemma star_large {k : ℕ} (hk : 4 ≤ k) :
    ((k:ℝ)+1)/4 - 127/500 ≤ starVal k := by
  rcases hk.eq_or_lt with rfl|h
  · norm_num [starVal,gain]
  have a : (5:ℝ) ≤ k := by exact_mod_cast h
  have b : (32:ℝ) ≤ 2^k := by
    calc
      (32:ℝ) = 2^5 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h
  let p : ℝ := 1 / (1 + 2^k)
  have p0 : 0 < p := by unfold p; positivity
  have p1 : p ≤ 1/3 := by unfold p; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have c : (k:ℝ)/4 ≤ (1-p)*(1-k/2)^2 := by
    nlinarith only [a,sq_nonneg ((k:ℝ)-5),mul_nonneg (sub_nonneg.mpr p1)
      (sq_nonneg (1-(k:ℝ)/2))]
  change _ ≤ (1-p)*((k:ℝ)/4) + p*(1-p)*(1-k/2)^2
  linarith only [mul_le_mul_of_nonneg_left c p0.le]

namespace Tree

def Hub : Tree → Prop
  | leaf => True
  | graft t u => t.Hub ∧ u = leaf

theorem hub_form {t : Tree} (ht : t.Hub) :
    ∃ k : ℕ, t.size = k+1 ∧ t.p = 1/(1+2^k) ∧ t.d = 1-(k:ℝ)/2 ∧
      t.V₀ = (k:ℝ)/4 ∧ t.V₁ = 0 := by
  induction t with
  | leaf => exact ⟨0,by norm_num⟩
  | graft t u it iu =>
    obtain ⟨ht,rfl⟩ := ht
    obtain ⟨k,hn,hp,hd,h0,h1⟩ := it ht
    refine ⟨k+1,by simp [hn],?_,by rw [d_graft,hd,a_leaf]; push_cast; ring,
      by rw [V₀_graft,h0,V_leaf]; push_cast; ring,by simp [h1]⟩
    have e := odds_graft t leaf
    rw [p_leaf,hp] at e
    have p0 := (graft t leaf).p_pos
    field_simp at e ⊢
    rw [pow_succ]
    linarith

lemma hub_eq {t : Tree} (h : t.Hub) : t.V = starVal (t.size-1) := by
  obtain ⟨k,hn,hp,hd,h0,h1⟩ := hub_form h
  rw [var_eq,hn,Nat.add_sub_cancel,hp,hd,h0,h1,mul_zero,add_zero]
  rfl

end Tree

end TV
