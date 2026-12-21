module

public import TreeVariance.Bounds

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Tree

/-- Balance after removal of the bulk linear term. -/
def A (t : Tree) := t.V - slope*t.size
def D (t : Tree) := t.V₀ - slope*t.size
def C (P : ℝ) (t : Tree) := (1-P)*t.A + P*t.D

/-- Data required of every proper child subtree, recursively. -/
def Ready : Tree → Prop
  | leaf => True
  | graft t u => t.Ready ∧ u.Ready ∧ lower u.size ≤ u.A

def mass (l : List Tree) : ℝ := (l.map (fun t => 1-t.p)).prod
def val (f : Tree → ℝ) (l : List Tree) := (l.map f).sum
def order (l : List Tree) : ℕ := (l.map size).sum

@[simp] lemma order_nil : order [] = 0 := rfl
@[simp] lemma order_cons (u : Tree) (l : List Tree) : order (u::l) = u.size + order l := rfl
@[simp] lemma mass_nil : mass [] = 1 := rfl
@[simp] lemma mass_cons (u : Tree) (l : List Tree) : mass (u::l) = (1-u.p)*mass l := rfl
@[simp] lemma val_nil (f : Tree → ℝ) : val f [] = 0 := rfl
@[simp] lemma val_cons (f : Tree → ℝ) (u : Tree) (l : List Tree) :
    val f (u::l) = f u + val f l := rfl

variable {t u : Tree} {l : List Tree} {P : ℝ}

lemma ready_iff : t.Ready ↔ ∀ u ∈ t.children, u.Ready ∧ lower u.size ≤ u.A := by
  induction t with
  | leaf => simp [Ready,children]
  | graft t u it _ => simp only [Ready,children,List.forall_mem_cons,it]; tauto

lemma size_eq (t : Tree) : t.size = order t.children + 1 := by
  induction t with
  | leaf => rfl
  | graft t u it _ => rw [size_graft,it,children,order_cons]; omega

lemma d_eq (t : Tree) : t.d = 1 - val a t.children := by
  induction t with
  | leaf => simp [children]
  | graft t u it _ => rw [d_graft,it,children,val_cons]; ring

lemma odds (t : Tree) : t.p / (1-t.p) = mass t.children := by
  induction t with
  | leaf => norm_num [children]
  | graft t u it _ =>
    rw [children,mass_cons,← it]
    have h := congrArg (fun x : ℝ => x⁻¹) (odds_graft t u)
    simpa only [inv_div,mul_inv_rev,div_one] using h

lemma D_eq (t : Tree) : t.D = val A t.children - slope := by
  induction t with
  | leaf => simp [D,children]
  | graft t u it _ =>
    unfold D at it ⊢
    rw [children,val_cons,V₀_graft,size_graft,Nat.cast_add]
    unfold A at it ⊢
    linarith

lemma right_eq (t : Tree) :
    t.V₁ - slope*t.size = val D t.children - slope := by
  induction t with
  | leaf => simp [children]
  | graft t u it _ =>
    rw [children,val_cons,V₁_graft,size_graft,Nat.cast_add]
    unfold D at it ⊢
    linarith

lemma val_C (P : ℝ) (l : List Tree) :
    val (C P) l = (1-P)*val A l + P*val D l := by
  induction l with
  | nil => simp
  | cons t l ih => rw [val_cons,val_cons,val_cons,ih,C]; ring

lemma A_eq (t : Tree) :
    t.A = val (C t.p) t.children - slope + t.p*(1-t.p)*t.d^2 := by
  rw [A,var_eq,val_C]
  have e := t.D_eq
  unfold D at e
  linear_combination (1-t.p)*e + t.p*t.right_eq

lemma A_floor {u : Tree} (h : lower u.size ≤ u.A) : 0.04333 ≤ u.A := by
  apply le_trans _ h
  unfold lower
  split_ifs <;> norm_num

lemma A_three {u : Tree} (h : lower u.size ≤ u.A) (n : 3 ≤ u.size) : 0.0797 ≤ u.A := by
  apply le_trans _ h
  unfold lower
  split_ifs <;> first | omega | norm_num

lemma A_five {u : Tree} (h : lower u.size ≤ u.A) (n : 5 ≤ u.size) : 0.0937 ≤ u.A := by
  apply le_trans _ h
  unfold lower
  split_ifs <;> first | omega | norm_num

lemma A_seven {u : Tree} (h : lower u.size ≤ u.A) (n : 7 ≤ u.size) : 0.0976 ≤ u.A := by
  apply le_trans _ h
  unfold lower
  split_ifs <;> first | omega | norm_num

lemma val_floor {f : Tree → ℝ} {b : ℝ} (h : ∀ u ∈ l, b ≤ f u) :
    (l.length:ℝ)*b ≤ val f l := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.length_cons,Nat.cast_succ,val_cons]
    linarith [ih h.2,h.1]

lemma D_degree (h : t.Ready) :
    (t.children.length:ℝ)*0.04333 - slope ≤ t.D := by
  rw [D_eq]
  exact sub_le_sub (val_floor fun _ hi => A_floor (ready_iff.mp h _ hi).2) le_rfl

lemma mass_le (l : List Tree) : 0 < mass l ∧ mass l ≤ 1 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have hp : 0 < 1-t.p := by linarith [t.p_half]
    rw [mass_cons]
    exact ⟨mul_pos hp ih.1, (mul_le_mul_of_nonneg_right
      (by linarith [t.p_pos] : 1-t.p ≤ 1) ih.1.le).trans (by simpa using ih.2)⟩

lemma mass_lower (l : List Tree) : (1/2:ℝ)^l.length ≤ mass l := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [mass_cons,List.length_cons,pow_succ']
    exact mul_le_mul (by linarith [t.p_half]) ih (by positivity)
      (by linarith [t.p_half])

lemma small_p (h : t.p < 1/5) : 3 ≤ t.children.length := by
  by_contra! hn
  have a : (1/2:ℝ)^2 ≤ t.p/(1-t.p) := by
    rw [odds]; exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show t.children.length ≤ 2 by omega)).trans (mass_lower _)
  rw [le_div_iff₀ (by linarith)] at a
  linarith

lemma odds_le_each (h : u ∈ t.children) : t.p/(1-t.p) ≤ 1-u.p := by
  rw [odds]
  suffices w : ∀ l : List Tree, u ∈ l → mass l ≤ 1-u.p from w _ h
  intro l
  induction l with
  | nil => simp
  | cons v l ih =>
    intro hu
    rw [mass_cons]
    rcases List.mem_cons.mp hu with rfl|hl
    · exact mul_le_of_le_one_right (by linarith [u.p_half]) (mass_le l).2
    exact (mul_le_of_le_one_left (mass_le l).1.le (by linarith [v.p_pos])).trans (ih hl)

end Tree
end TV
