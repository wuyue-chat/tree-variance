module

public import TreeVariance.Short

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
namespace TV

namespace Tree

variable {t u : Tree} {P : ℝ}

/-- Induction data for a single branch. -/
def Sound (t : Tree) := t.Ready ∧ lower t.size ≤ t.A

structure Branch (t : Tree) (P : ℝ) : Prop where
  ok : t.Sound
  pos : 0 < P
  half : P ≤ 1/2
  rel : P ≤ (1-P)*(1-t.p)

lemma Ready.branch (h : t.Ready) (m : u ∈ t.children) : Branch u t.p :=
  ⟨ready_iff.mp h u m,t.p_pos,t.p_half,by
    have g := odds_le_each m
    rw [div_le_iff₀ (by linarith [t.p_half] : 0<1-t.p),mul_comm] at g
    exact g⟩

lemma Sound.many (h : t.Sound) (n : 3 ≤ t.children.length) : 0.0405 ≤ t.D := by
  have m : (3:ℝ) ≤ t.children.length := by exact_mod_cast n
  linarith [D_degree h.1,slope_range.2]

lemma Sound.one (h : t.Sound) (e : t.children=[u]) :
    u.Sound ∧ t.size=u.size+1 ∧ 1/3 ≤ t.p ∧ t.D=u.A-slope := by
  have m := ready_iff.mp h.1
  have n := t.size_eq
  have o := t.odds
  have d := t.D_eq
  rw [e] at m n o d
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,order_cons,order_nil,add_zero,mass_cons,
    mass_nil,mul_one,val_cons,val_nil] at m n o d
  refine ⟨m,n,?_,d⟩
  have a : 1/2 ≤ t.p/(1-t.p) := by linarith [u.p_half]
  rw [le_div_iff₀ (by linarith [t.p_half])] at a
  linarith

lemma Sound.two (h : t.Sound) (n : 5 ≤ t.size) {v : Tree}
    (e : t.children = [u,v]) :
    0.0335 ≤ t.D ∨ (t.size=5 ∧ 1/4 ≤ t.p ∧ -0.0028 ≤ t.D) := by
  have m := ready_iff.mp h.1
  have s := t.size_eq
  have o := t.odds
  have d := t.D_eq
  rw [e] at m s o d
  simp only [List.forall_mem_cons,order_cons,order_nil,add_zero,mass_cons,mass_nil,
    mul_one,val_cons,val_nil] at m s o d
  rcases (show 3 ≤ u.size ∨ 3 ≤ v.size ∨ (u.size=2 ∧ v.size=2) by omega) with f|f|⟨f,g⟩
  · left; linarith [A_three m.1.2 f,A_floor m.2.1.2,slope_range.2]
  · left; linarith [A_three m.2.1.2 f,A_floor m.1.2,slope_range.2]
  right
  refine ⟨by omega,?_,by linarith [A_floor m.1.2,A_floor m.2.1.2,slope_range.2]⟩
  rw [size_two.mp f,size_two.mp g,edge_p,div_eq_iff (by linarith [t.p_half] : 1-t.p ≠ 0)] at o
  linarith [t.p_half]

lemma Sound.deletion (h : t.Sound) (n : 5 ≤ t.size) :
    -0.00975 ≤ t.D ∧ (6 ≤ t.size → 0.0042 ≤ t.D) ∧ (t.p < 1/4 → 0.0335 ≤ t.D) := by
  have en := t.size_eq
  match e : t.children with
  | [] => rw [e,order_nil] at en; omega
  | [v] =>
    obtain ⟨a,b,p,d⟩ := h.one e
    have f : 0.0797 ≤ v.A := A_three a.2 (by omega)
    refine ⟨by linarith [slope_range.2],?_,fun _ => by linarith⟩
    intro n'
    linarith [A_five a.2 (by omega),slope_range.2]
  | [v,w] =>
    rcases h.two n e with k|⟨k,l,f⟩
    · exact ⟨by linarith,fun _ => by linarith,fun _ => k⟩
    · exact ⟨by linarith,by omega,fun a => (a.not_ge l).elim⟩
  | _::_::_::_ =>
    have k := h.many (by rw [e];simp)
    exact ⟨by linarith,fun _ => by linarith,fun _ => by linarith⟩

lemma Sound.six (h : t.Sound) (n : t.size=6) : 0.0194 ≤ t.D := by
  have m := t.size_eq
  match e : t.children with
  | [] => rw [e,order_nil] at m; omega
  | [v] =>
    obtain ⟨a,b,_,d⟩ := h.one e
    have f : 0.1089 ≤ v.A := by simpa [lower,show v.size=5 by omega] using a.2
    linarith [slope_range.2]
  | [v,w] =>
    rcases h.two (by omega) e with a|⟨a,_⟩
    · linarith
    · omega
  | _::_::_::_ => linarith [h.many (by rw [e];simp)]

lemma Sound.rare (h : t.Sound) (n : 5 ≤ t.size) (hp : t.p < 1/4) :
    0.0405 ≤ t.D := by
  have m := t.size_eq
  match e : t.children with
  | [] => rw [e,order_nil] at m; omega
  | [v] => linarith [(h.one e).2.2.1]
  | [v,w] =>
    have a := ready_iff.mp h.1
    have d := t.D_eq
    have g := t.odds
    rw [e] at a d g
    simp only [List.forall_mem_cons,mass_cons,mass_nil,mul_one,val_cons,val_nil,add_zero] at a d g
    rw [div_eq_iff (by linarith : 1-t.p ≠ 0)] at g
    have vc := v.size_pos
    have wc := w.size_pos
    by_cases x : v.size=1
    · have r : 0.16055 ≤ v.A := by simpa [x,lower] using a.1.2
      linarith [A_floor a.2.1.2,slope_range.2]
    by_cases y : w.size=1
    · have r : 0.16055 ≤ w.A := by simpa [y,lower] using a.2.1.2
      linarith [A_floor a.1.2,slope_range.2]
    by_cases z : v.size=2
    · rw [size_two.mp z,edge_p] at g
      nlinarith [w.p_half]
    by_cases q : w.size=2
    · rw [size_two.mp q,edge_p] at g
      nlinarith [v.p_half]
    linarith [A_three a.1.2 (by omega),A_three a.2.1.2 (by omega),slope_range.2]
  | _::_::_::_ => exact h.many (by rw [e]; simp)

lemma C_mono {a b : ℝ} (h : Branch t P) (x : a ≤ t.A) (y : b ≤ t.D) :
    (1-P)*a + P*b ≤ C P t := add_le_add
  (mul_le_mul_of_nonneg_left x (by linarith [h.half]))
  (mul_le_mul_of_nonneg_left y h.pos.le)

lemma Branch.high (h : Branch t P) (n : 3 ≤ t.size) (e : 1/4 ≤ t.p) :
    P ≤ 3/7 ∧ (0.0797-0.0375*P ≤ C P t ∨ 0.0937-0.0895*P ≤ C P t) := by
  have o : P ≤ 3/7 := by nlinarith only [e,h.rel,h.half]
  refine ⟨o,?_⟩
  rcases (show t.size=3 ∨ t.size=4 ∨ t.size=5 ∨ 6 ≤ t.size by omega) with x|x|x|x
  · have l := three_data x
    right; linarith [C_mono h l.1 l.2.1,h.pos]
  · have l := four_data x
    left; linarith [C_mono h l.1 l.2.1]
  · have l : 0.1089 ≤ t.A := by simpa [lower,x] using h.ok.2
    right; linarith [C_mono h l (h.ok.deletion (by omega)).1]
  · right; linarith [C_mono h (A_five h.ok.2 (by omega)) ((h.ok.deletion (by omega)).2.1 x)]

lemma Branch.low (h : Branch t P) (n : 3 ≤ t.size) (e : t.p < 1/4) :
    0.0937-0.0602*P ≤ C P t := by
  rcases (show t.size=3 ∨ t.size=4 ∨ 5 ≤ t.size by omega) with x|x|x
  · have l := three_data x
    linarith [C_mono h l.1 (l.2.2.2 e),h.half]
  · have l := four_data x
    linarith [C_mono h (l.2.2.2 e) l.2.1,h.half,h.pos]
  · linarith [C_mono h (A_five h.ok.2 x) ((h.ok.deletion x).2.2 e)]

lemma Branch.long (h : Branch t P) (n : 3 ≤ t.size) :
    0.055 ≤ C P t ∧ (P ≤ 1/3 → 0.0638 ≤ C P t) := by
  rcases lt_or_ge t.p (1/4) with e|e
  · have v := h.low n e
    constructor <;> intros <;> linarith [h.half]
  obtain ⟨o,a|a⟩ := h.high n e <;> constructor <;> intros <;> linarith

lemma Branch.leaf_bound (h : Branch leaf P) : P ≤ 1/3 ∧ 0.16055-P/4 ≤ C P leaf := by
  have g := h.rel
  rw [p_leaf] at g
  rw [leaf_C]
  constructor <;> linarith [slope_range.2]

lemma Branch.edge_bound (h : Branch edge P) : 0.04333 + 0.02777*P ≤ C P edge := by
  rw [edge_C]
  linarith [h.pos,slope_range.2]

lemma Branch.any (h : Branch t P) : 0.04333 ≤ C P t := by
  have := t.size_pos
  rcases (show t.size=1 ∨ t.size=2 ∨ 3 ≤ t.size by omega) with e|e|e
  · obtain rfl := (size_one t).mp e
    linarith [h.leaf_bound.1,h.leaf_bound.2]
  · obtain rfl := size_two.mp e
    linarith [h.pos,h.edge_bound]
  · linarith [(h.long e).1]


lemma Branch.sharp (h : Branch t P) (n : 3 ≤ t.size) (e : t.size ≠ 4) (u : 1/4 ≤ t.p) :
    0.0937-0.0847*P ≤ C P t := by
  have hp := h.pos
  have q := (h.high n u).1
  rcases (show t.size=3 ∨ t.size=5 ∨ t.size=6 ∨ 7 ≤ t.size by omega) with x|x|x|x
  · have v := h.rel
    rw [three_p x u] at v
    have y := three_data x
    linarith [C_mono h y.1 y.2.1]
  · have a : 0.1089 ≤ t.A := by simpa [lower,x] using h.ok.2
    linarith [C_mono h a (h.ok.deletion (by omega)).1]
  · linarith [C_mono h (A_five h.ok.2 (by omega)) (h.ok.six x)]
  · linarith [C_mono h (A_seven h.ok.2 x) ((h.ok.deletion (by omega)).2.1 (by omega))]

lemma Branch.rare (h : Branch t P) (n : 3 ≤ t.size) (e : t.size ≠ 4) (u : t.p < 1/4) :
    0.0937-0.0532*P ≤ C P t := by
  rcases (show t.size=3 ∨ 5 ≤ t.size by omega) with x|x
  · have y := three_data x
    linarith [C_mono h y.1 (y.2.2.2 u), h.half]
  · linarith [C_mono h (A_five h.ok.2 x) (h.ok.rare x u)]

end Tree
end TV
