module

public import TreeVariance.Heavy

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Tree

variable {t u v : Tree} {k : ℕ}

structure Same (t u : Tree) : Prop where
  sz : t.size = u.size
  law : t.law = u.law

lemma Same.W_eq (a : Same t u) : t.W = u.W := by
  unfold W p V V₀ Tree.a d Tree.p
  rw [a.sz,a.law]

lemma Same.V_eq (a : Same t u) : t.V = u.V := by
  rw [V,V,a.law]

lemma Same.more (a : Same t (graft (center k) u)) :
    Same (graft t leaf) (graft (center (k+1)) u) := by
  constructor
  · rw [size_graft,a.sz,center.eq_2,size_graft,size_graft,size_graft]
    omega
  · rw [law_graft,a.law,center.eq_2,law_graft,law_graft,law_graft,Split.exchange]

/-- If the total slack carried by branches is small, then at most one
child is a non-leaf, and that child is itself a star rooted in one of two ways. -/
inductive Shape : Tree → Prop
  | bush (k : ℕ) : Shape (center k)
  | one {t : Tree} (k : ℕ) (u : Tree) (h : Light u) (eq : Same t (graft (center k) u))
      (ord : k = 0 → t = graft leaf u) (lo : 0.15 ≤ t.carried) : Shape t
  | many {t : Tree} (h : 0.29 ≤ t.carried) : Shape t

lemma center_carried (k : ℕ) : (center k).carried = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [center,carried,ih]

lemma Shape.sign (h : Shape t) : 0 ≤ t.carried := by
  cases h with
  | bush k => rw [center_carried]
  | one _ _ _ _ _ m => linarith
  | many m => linarith

lemma Shape.reduce (h : Shape t) : t = leaf ∨ t.Light ∨ 0.29 ≤ t.W := by
  cases h with
  | bush k =>
    cases k with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (Or.inl (Light.hub _ (by omega)))
  | @one t k u g eq ord _ =>
    right
    cases g with
    | hub j hj =>
      by_cases e : k=0
      · rw [ord e]; exact Or.inl (Light.tip j hj)
      right
      rw [eq.W_eq]
      exact heavy (Light.hub _ hj) (center_step (by omega) hj)
    | tip j hj =>
      right
      rw [eq.W_eq]
      exact heavy (Light.tip _ hj) (outer_step k hj)
  | many m => exact Or.inr (Or.inr (m.trans (carry_le _)))

theorem shape (t : Tree) : Shape t := by
  induction t with
  | leaf => exact Shape.bush 0
  | graft t u ht hu =>
    have a := ht.sign
    rcases hu.reduce with e|b|c
    · subst u
      cases ht with
      | bush k => exact Shape.bush (k+1)
      | one k y h eq _ lo =>
        exact Shape.one (k+1) y h eq.more (by omega) (by simpa [carried] using lo)
      | many h => exact Shape.many (by simpa [carried] using h)
    · have f := b.W_bound
      cases ht with
      | bush k =>
        exact Shape.one k u b ⟨rfl,rfl⟩ (by rintro rfl; rfl) (by
          rw [carried]; linarith)
      | one _ _ _ _ _ j => exact Shape.many (by rw [carried]; linarith)
      | many j => exact Shape.many (by rw [carried]; linarith)
    · exact Shape.many (by rw [carried]; linarith)

lemma high_size (h : 0.29 ≤ t.carried) : 4 ≤ t.size := by
  have n := t.size_pos
  by_contra! g
  rcases (show t.size=1 ∨ t.size=2 ∨ t.size=3 by omega) with f|f|f
  · rw [(size_one t).mp f,carried] at h; norm_num at h
  · cases t with
    | leaf => simp at f
    | graft t u =>
      have := t.size_pos
      have := u.size_pos
      rw [size_graft] at f
      rw [(size_one t).mp (by omega),(size_one u).mp (by omega),carried,carried,W_leaf] at h
      norm_num at h
  · have alt : t = graft (graft leaf leaf) leaf ∨ t = graft leaf (graft leaf leaf) := by
      cases t with
      | leaf => simp at f
      | graft t u =>
        rw [size_graft] at f
        have := t.size_pos
        have := u.size_pos
        have pair (s : Tree) (m : s.size = 2) : s = graft leaf leaf := by
          cases s with
          | leaf => simp at m
          | graft x y =>
            rw [size_graft] at m
            have := x.size_pos
            have := y.size_pos
            rw [(size_one x).mp (by omega),(size_one y).mp (by omega)]
        rcases (show t.size=1 ∨ t.size=2 by omega) with x|x
        · exact Or.inr (by rw [(size_one t).mp x,pair u (by omega)])
        exact Or.inl (by rw [pair t x,(size_one u).mp (by omega)])
    rcases alt with rfl|rfl
    · norm_num [carried] at h
    rw [carried,carried,zero_add,W] at h
    have m := le_max_right (graft leaf leaf).V (graft leaf leaf).V₀
    have z := fee_nonneg (graft leaf leaf).p_pos (graft leaf leaf).p_half (graft leaf leaf).a
    simp only [size_graft,size_leaf,V₀_graft,V₀_leaf,V_leaf] at h m
    norm_num at h
    linarith

end Tree
end TV
