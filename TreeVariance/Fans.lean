module

public import TreeVariance.Upper

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Jet

lemma pair_comm (a b : Jet) : a.pair b = b.pair a := by
  ext <;> simp only [pair] <;> ring

lemma pair_assoc (a b c : Jet) : (a.pair b).pair c = a.pair (b.pair c) := by
  ext <;> simp only [pair] <;> ring

lemma exchange (a b c : Jet) : (a.pair b).pair c = (a.pair c).pair b := by
  rw [pair_assoc,pair_comm b c,← pair_assoc]

end Jet

namespace Split

lemma exchange (a b c : Split) : (a.join b).join c = (a.join c).join b := by
  ext1 <;> exact Jet.exchange _ _ _

lemma turn (a b : Split) : (a.join b).all = (b.join a).all := by
  ext <;> simp only [join,all,Jet.mix,Jet.pair] <;> ring

end Split

namespace Tree

def center : ℕ → Tree
  | 0 => leaf
  | k+1 => graft (center k) leaf

def outer (k : ℕ) := graft leaf (center k)

def q (k : ℕ) : ℝ := 1/(1+2^k)

variable {k l : ℕ} {t u : Tree}

lemma center_size (k : ℕ) : (center k).size = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [center,ih]

lemma center_hub (k : ℕ) : (center k).Hub := by
  induction k with
  | zero => exact True.intro
  | succ k ih => exact ⟨ih,rfl⟩

lemma center_of_hub (h : t.Hub) : t = center (t.size-1) := by
  induction t with
  | leaf => rfl
  | graft t u ih _ =>
    obtain ⟨h,rfl⟩ := h
    rw [size_graft,size_leaf,Nat.add_sub_cancel]
    have e : center t.size = (center (t.size-1)).graft leaf := by
      rw [← center.eq_2,Nat.succ_eq_add_one,Nat.sub_add_cancel t.size_pos]
    rw [e,← ih h]

lemma parameters (k : ℕ) : (center k).p = q k ∧ (center k).d = 1-(k:ℝ)/2 ∧
    (center k).V₀ = (k:ℝ)/4 ∧ (center k).V₁ = 0 := by
  obtain ⟨j,m,h⟩ := hub_form (center_hub k)
  rw [center_size] at m
  obtain rfl := Nat.add_right_cancel m
  exact h

lemma center_V (k : ℕ) : (center k).V = starVal k := by
  rw [hub_eq (center_hub k),center_size,Nat.add_sub_cancel]

lemma outer_V (k : ℕ) : (outer k).V = starVal (k+1) := by
  rw [← center_V,center.eq_2,outer,V,V,law_graft,law_graft,Split.turn]

lemma outer_V₀ (k : ℕ) : (outer k).V₀ = starVal k := by simp [outer,center_V]

lemma attach_p (k : ℕ) (u : Tree) :
    (graft (center k) u).p = (1-u.p) / (1-u.p+2^k) := by
  have e := odds_graft (center k) u
  have m := (graft (center k) u).p_pos
  have a : 0 < 1-u.p := by linarith [u.p_half]
  rw [(parameters k).1,q] at e
  field_simp at e ⊢
  linarith

lemma q_pos (k : ℕ) : 0 < q k := by unfold q; positivity
lemma q_le {x : ℝ} (h : x ≤ 2^k) (hx : 0 ≤ x) : q k ≤ 1/(1+x) := by
  unfold q
  gcongr

lemma q_small (hk : 1 ≤ k) : q k ≤ 1/3 := by
  have w : (2:ℝ) ≤ 2^k := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
  exact (q_le w (by norm_num)).trans (by norm_num)

lemma star_spread (hk : 1 ≤ k) :
    starVal k + 0.21 ≤ ((k:ℝ)+1)/4 := by
  by_cases z : k < 8
  · interval_cases k <;> norm_num [starVal,gain]
  have j : ((k:ℝ)/2-1)^2 ≤ 0.04*(1+2^k) := by
    have y : 8 ≤ k := by omega
    clear hk z
    induction k, y using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have a : (8:ℝ) ≤ k := by exact_mod_cast hk
      rw [pow_succ (2:ℝ) k, Nat.cast_succ]
      nlinarith only [a,ih,sq_nonneg ((k:ℝ)-8)]
  have m : q k * ((k:ℝ)/2-1)^2 ≤ 0.04 := by
    rw [q,one_div,inv_mul_le_iff₀ (by positivity),mul_comm _ (0.04:ℝ)]; exact j
  change (1-q k)*((k:ℝ)/4)+gain (q k) (1-(k:ℝ)/2) + _ ≤ _
  unfold gain
  linarith only [m, sq_nonneg (q k*((k:ℝ)/2-1)), mul_nonneg (q_pos k).le
    (by positivity : 0 ≤ (k:ℝ))]

lemma center_a (hk : 1 ≤ k) : -0.1 ≤ (center k).a ∧ (center k).a ≤ 1/6 := by
  rw [a,(parameters k).1,(parameters k).2.1]
  have m : (1:ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · have l : (k:ℝ)/2-1 ≤ 0.1*(1+2^k) := by
      by_cases h : k < 3
      · interval_cases k <;> norm_num
      have y : 3 ≤ k := by omega
      clear m hk h
      induction k, y using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have b : (8:ℝ) ≤ 2^k := by
          apply le_trans (by norm_num : (8:ℝ) ≤ 2^3)
          exact pow_le_pow_right₀ (by norm_num) hk
        rw [Nat.cast_succ,pow_succ (2:ℝ) k]
        linarith
    rw [q,one_div,le_inv_mul_iff₀ (by positivity)]
    linarith
  · nlinarith only [q_small hk,m,q_pos k]

lemma outer_params (hk : 1 ≤ k) : 2/5 ≤ (outer k).p ∧
    1/3 ≤ (outer k).a ∧ (outer k).a ≤ 0.55 ∧ (outer k).d ≤ 1.1 := by
  have h : (outer k).p = (1-q k)/(1-q k+1) := by
    simpa only [center,outer,(parameters k).1,pow_zero] using attach_p 0 (center k)
  have hq := q_small hk
  have hp : 2/5 ≤ (outer k).p := by
    rw [h,le_div_iff₀ (by linarith)]
    linarith
  have g : (outer k).d = 1-(center k).a := by rw [outer,d_graft,d_leaf]
  have he := center_a hk
  rw [a]
  refine ⟨hp,?_,?_,by linarith [he.1]⟩
  · nlinarith [he.2]
  · nlinarith [he.1, (outer k).p_half]

end Tree
end TV
