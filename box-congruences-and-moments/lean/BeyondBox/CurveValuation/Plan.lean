module

public import BeyondBox.CurveValuation.Primary
public import BeyondBox.CurveValuation.Count
public import BeyondBox.CurveValuation.Restrict

/-!
# A single summable schedule of degree controls
-/

@[expose] public section

noncomputable section

open Filter Polynomial Finset BeyondBox.Size BeyondBox.Discs
open scoped Classical Topology

namespace BeyondBox.CurveValuation

open Stage Gauge

variable {ι : Type} {U : Stream ι} {T : Tape U} {K : Subfield U.Limit}

structure Plan (T : Tape U) (K : Subfield U.Limit) where
  p : K → Bool → T.Code
  denominator : ∀ x, T.decode (p x true) ≠ 0
  ratio : ∀ x, T.decode (p x false) = (x:U.Limit) * T.decode (p x true)
  size : K → ℝ
  degree : ∀ x b, ∀ᶠ i in U.l, ((T.read i (p x b)).natDegree:ℝ) ≤ size x * T.length i
  fee : K → ℝ
  pos : ∀ x, 0 < fee x
  bound : ∀ a : Finset K, ∑ x ∈ a, size x * fee x ≤ 2

namespace Plan

variable (A : Plan T K)

theorem prepare [Countable K] (h : K ≤ T.field) : Nonempty (Plan T K) := by
  have rep (x : K) : ∃ p q : T.Code, T.decode q ≠ 0 ∧ T.decode p = (x:U.Limit) * T.decode q :=
    h x.property
  choose p q hq hp using rep
  choose c hc hc' using fun x => T.degree (p x)
  choose d hd hd' using fun x => T.degree (q x)
  obtain ⟨w,hw,hb⟩ := weights K
  have hl (x : K) : 0 < c x + d x + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (hc x) (hd x)) one_pos
  refine ⟨⟨fun x b => if b then q x else p x,hq,hp,fun x => c x + d x,?_,
    fun x => w x / (c x + d x + 1),fun x => div_pos (hw x) (hl x),?_⟩⟩
  · intro x b
    filter_upwards [hc' x,hd' x] with i hi hj
    cases b
    · exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hd x)) (T.pos i).le)
    exact hj.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hc x)) (T.pos i).le)
  intro a
  refine le_trans (sum_le_sum fun x _ => ?_) (hb a)
  rw [← mul_div_assoc,div_le_iff₀ (hl x)]
  nlinarith [hw x]

theorem numerator {x : K} (hx : x ≠ 0) : T.decode (A.p x false) ≠ 0 := by
  rw [A.ratio]
  exact mul_ne_zero (by exact_mod_cast hx) (A.denominator x)

abbrev Index (s : Stage ι K) := Bool ⊕ (↥(active s) × Bool)

def marking (x : K) (s : Stage ι K) : Marking (T.A s.2) where
  J := Index s
  p
    | .inl b => T.read s.2 (A.p x b)
    | .inr (y,b) => T.read s.2 (A.p y b)
  w
    | .inl _ => 1 / T.length s.2
    | .inr (y,_) => A.fee y / T.length s.2
  a
    | .inl b => if b then -(1 / T.length s.2) else 1 / T.length s.2
    | .inr _ => 0
  pos := by
    rintro (b|⟨y,b⟩)
    · exact div_pos one_pos (T.pos _)
    exact div_pos (A.pos y) (T.pos _)

theorem simultaneous (x : K) :
    ∀ᶠ s : Stage ι K in l U K,
      (∀ b, ((T.read s.2 (A.p x b)).natDegree:ℝ) ≤ A.size x * T.length s.2) ∧
      (∀ y : ↥(active s), ∀ b, ((T.read s.2 (A.p y b)).natDegree:ℝ)
        ≤ A.size y * T.length s.2) := by
  apply Stage.lift
  refine Eventually.of_forall fun a => ?_
  apply Eventually.and
  · exact eventually_all.mpr (A.degree x)
  exact eventually_all.mpr fun y : ↥a.1 => eventually_all.mpr (A.degree y.val)

theorem mass (x : K) :
    ∀ᶠ s : Stage ι K in l U K, 2 + (∑ j, ((A.marking x s).p j).natDegree *
      (2 * (A.marking x s).w j)) ≤ 10 + 4 * A.size x := by
  filter_upwards [A.simultaneous x] with s hs
  have hm := T.pos s.2
  have go (y : K) (b : Bool) (w : ℝ) (hw : 0 ≤ w)
      (h : ((T.read s.2 (A.p y b)).natDegree:ℝ) ≤ A.size y * T.length s.2) :
      (T.read s.2 (A.p y b)).natDegree * (2 * (w / T.length s.2)) ≤ 2 * (A.size y * w) := by
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    field_simp
  change 2 + (∑ j : Index s, _) ≤ _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hb : (∑ y : ↥(active s), 4 * (A.size y * A.fee y)) ≤ 8 := by
    rw [← mul_sum]
    have h := A.bound (active s)
    rw [← sum_attach] at h
    change 4 * ∑ y ∈ (active s).attach, A.size y * A.fee y ≤ 8
    linarith
  refine le_trans (add_le_add le_rfl (add_le_add
    (show (∑ b : Bool, (T.read s.2 (A.p x b)).natDegree * (2 * (1 / T.length s.2))) ≤
      4 * A.size x from ?_) (le_trans (sum_le_sum fun y _ => ?_) hb))) (by linarith)
  · rw [Fintype.sum_bool]
    linarith [go x true 1 zero_le_one (hs.1 true),go x false 1 zero_le_one (hs.1 false)]
  rw [Fintype.sum_bool]
  change (T.read s.2 (A.p y true)).natDegree * (2 * (A.fee y / T.length s.2)) +
    (T.read s.2 (A.p y false)).natDegree * (2 * (A.fee y / T.length s.2)) ≤ _
  linarith [go y true _ (A.pos y).le (hs.2 y true),go y false _ (A.pos y).le (hs.2 y false)]

end Plan

end BeyondBox.CurveValuation
