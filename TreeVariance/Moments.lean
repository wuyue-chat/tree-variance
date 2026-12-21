module

public import TreeVariance.Scalar

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

/-! Raw counting measures. The moments count all independent sets, including the empty set. -/

@[ext] structure Jet where
  z : ℝ
  m : ℝ
  h : ℝ

namespace Jet

def atSize (n : ℕ) : Jet := ⟨1,n,(n:ℝ)^2⟩
def mix (a b : Jet) : Jet := ⟨a.z+b.z, a.m+b.m, a.h+b.h⟩
def pair (a b : Jet) : Jet :=
  ⟨a.z*b.z, a.m*b.z+a.z*b.m, a.h*b.z+2*a.m*b.m+a.z*b.h⟩
def mean (a : Jet) : ℝ := a.m / a.z
def var (a : Jet) : ℝ := a.h / a.z - a.mean ^ 2

@[simp] lemma atSize_z (n : ℕ) : (atSize n).z = 1 := rfl
@[simp] lemma atSize_mean (n : ℕ) : (atSize n).mean = n := by simp [mean,atSize]
@[simp] lemma atSize_var (n : ℕ) : (atSize n).var = 0 := by simp [var,mean,atSize]
@[simp] lemma mix_z (a b : Jet) : (mix a b).z = a.z + b.z := rfl
@[simp] lemma pair_z (a b : Jet) : (pair a b).z = a.z * b.z := rfl

variable {a b : Jet}

lemma pair_mean (ha : 0 < a.z) (hb : 0 < b.z) :
    (pair a b).mean = a.mean + b.mean := by
  simp only [mean,pair]
  field_simp

lemma pair_var (ha : 0 < a.z) (hb : 0 < b.z) :
    (pair a b).var = a.var + b.var := by
  rw [var,pair_mean ha hb]
  simp only [var,mean,pair]
  field_simp
  ring

lemma mix_mean (ha : 0 < a.z) (hb : 0 < b.z) :
    (mix a b).mean = a.mean + b.z / (a.z+b.z) * (b.mean-a.mean) := by
  simp only [mean,mix]
  field_simp
  ring

lemma mix_var (ha : 0 < a.z) (hb : 0 < b.z) :
    let p := b.z / (a.z+b.z)
    (mix a b).var = (1-p)*a.var+p*b.var+p*(1-p)*(b.mean-a.mean)^2 := by
  dsimp only
  rw [var,mix_mean ha hb]
  simp only [var,mean,mix]
  field_simp
  ring

end Jet

@[ext] structure Split where
  no : Jet
  yes : Jet

namespace Split
def all (x : Split) : Jet := x.no.mix x.yes
def single : Split := ⟨Jet.atSize 0,Jet.atSize 1⟩
def join (x y : Split) : Split := ⟨x.no.pair y.all, x.yes.pair y.no⟩

@[simp] lemma all_z (x : Split) : x.all.z = x.no.z+x.yes.z := rfl

end Split

/-- A rooted tree is a single vertex, or a rooted tree with one further
child subtree attached to its root. The order of grafts is immaterial. -/
inductive Tree
  | leaf
  | graft (main branch : Tree)
  deriving DecidableEq

namespace Tree

def size : Tree → ℕ
  | leaf => 1
  | graft t u => t.size + u.size

def children : Tree → List Tree
  | leaf => []
  | graft t u => u :: t.children

def law : Tree → Split
  | leaf => Split.single
  | graft t u => t.law.join u.law

def p (t : Tree) := t.law.yes.z / t.law.all.z
def d (t : Tree) := t.law.yes.mean - t.law.no.mean
def a (t : Tree) := t.p * t.d
def V (t : Tree) := t.law.all.var
def V₀ (t : Tree) := t.law.no.var
def V₁ (t : Tree) := t.law.yes.var

variable (t u : Tree)

@[simp] lemma size_leaf : leaf.size = 1 := rfl
@[simp] lemma size_graft : (graft t u).size = t.size + u.size := rfl
lemma size_pos : 1 ≤ t.size := by
  induction t with
  | leaf => rfl
  | graft t u ht hu => rw [size_graft]; omega

lemma size_one : t.size = 1 ↔ t = leaf := by
  cases t with
  | leaf => simp
  | graft t u => have := t.size_pos; have := u.size_pos; simp; omega

@[simp] lemma law_graft : (graft t u).law = t.law.join u.law := rfl
@[simp] lemma law_leaf : leaf.law = Split.single := rfl

lemma weights : 0 < t.law.yes.z ∧ t.law.yes.z ≤ t.law.no.z := by
  induction t with
  | leaf => simp [Split.single]
  | graft t u ht hu =>
    simp only [law_graft,Split.join,Jet.pair_z,Split.all_z]
    exact ⟨mul_pos ht.1 (hu.1.trans_le hu.2), mul_le_mul ht.2
      (le_add_of_nonneg_right hu.1.le) (hu.1.trans_le hu.2).le (ht.1.trans_le ht.2).le⟩

lemma yes_pos : 0 < t.law.yes.z := t.weights.1
lemma no_pos : 0 < t.law.no.z := t.yes_pos.trans_le t.weights.2
lemma all_pos : 0 < t.law.all.z := add_pos t.no_pos t.yes_pos
lemma p_pos : 0 < t.p := div_pos t.yes_pos t.all_pos
lemma p_half : t.p ≤ 1/2 := by
  unfold p
  rw [div_le_iff₀ t.all_pos,Split.all_z]
  linarith [t.weights.2]

lemma one_sub : 1-t.p = t.law.no.z / t.law.all.z := by
  unfold p
  have h := t.all_pos
  field_simp
  rw [Split.all_z]
  ring

lemma mean_eq : t.law.all.mean = t.law.no.mean + t.a :=
  Jet.mix_mean t.no_pos t.yes_pos
lemma var_eq : t.V = (1-t.p)*t.V₀ + t.p*t.V₁ + t.p*(1-t.p)*t.d^2 :=
  Jet.mix_var t.no_pos t.yes_pos

@[simp] lemma p_leaf : leaf.p = 1/2 := by norm_num [p,Split.single]
@[simp] lemma d_leaf : leaf.d = 1 := by norm_num [d,Split.single]
@[simp] lemma a_leaf : leaf.a = 1/2 := by norm_num [a]
@[simp] lemma V₀_leaf : leaf.V₀ = 0 := by simp [V₀,Split.single]
@[simp] lemma V₁_leaf : leaf.V₁ = 0 := by simp [V₁,Split.single]
@[simp] lemma V_leaf : leaf.V = 1/4 := by rw [var_eq]; norm_num

lemma odds_graft :
    (1-(graft t u).p) / (graft t u).p = (1-t.p)/t.p * (1/(1-u.p)) := by
  rw [one_sub,one_sub,one_sub]
  unfold p
  rw [div_div_div_cancel_right₀ (graft t u).all_pos.ne',
    div_div_div_cancel_right₀ t.all_pos.ne',law_graft]
  simp only [Split.join,Jet.pair_z]
  field_simp [t.yes_pos,u.no_pos,u.all_pos]

@[simp] lemma d_graft : (graft t u).d = t.d - u.a := by
  simp only [d,law_graft,Split.join]
  rw [Jet.pair_mean t.yes_pos u.no_pos, Jet.pair_mean t.no_pos u.all_pos, u.mean_eq]
  ring

@[simp] lemma V₀_graft : (graft t u).V₀ = t.V₀ + u.V := Jet.pair_var t.no_pos u.all_pos
@[simp] lemma V₁_graft : (graft t u).V₁ = t.V₁ + u.V₀ := Jet.pair_var t.yes_pos u.no_pos

end Tree

end TV
