module

public import BeyondBox.NewDiscriminant.Bounds

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Counting arbitrary admissible finite sets
-/

@[expose] public section

noncomputable section

open Filter Finset BeyondBox.NewDiscriminant
open scoped Classical

namespace BeyondBox.NewPoints

variable {P : Type}

/-- The field discriminant cutoff for one finite set of points. -/
def Below (disc : P → ℕ) (X : ℝ) (A : Finset P) : Prop :=
  ∀ x ∈ A, (disc x : ℝ) ≤ X

/-- A bound uniform for all finite sets subject to the stated restriction. -/
def PointBound (disc : P → ℕ) (ok : Finset P → Prop) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ X : ℝ, 2 ≤ X → ∀ A, ok A → Below disc X A → (A.card : ℝ) ≤ C * X^(β+ε)

def AllPoints (_ : Finset P) := True

variable {disc : P → ℕ} {ok : Finset P → Prop} {β : ℝ}

/-- Failure with arbitrary implied constant produces a genuine divergent
sequence. A bounded range of X needs no pre-existing finiteness hypothesis. -/
theorem failure_sequence (hb : 0 ≤ β) (hf : ¬ PointBound disc ok β) :
    ∃ (γ : ℝ) (X : ℕ → ℝ) (E : ℕ → Finset P), β < γ ∧
      Tendsto X atTop atTop ∧
      ∀ i, 2 ≤ X i ∧ ok (E i) ∧ Below disc (X i) (E i) ∧ X i ^ γ ≤ ((E i).card : ℝ) := by
  unfold PointBound at hf
  push Not at hf
  obtain ⟨ε,hε,hf⟩ := hf
  let γ := β + ε
  have hγ : 0 < γ := add_pos_of_nonneg_of_pos hb hε
  let R (i : ℕ) := (i : ℝ) + 2
  have hr (i : ℕ) : 1 ≤ R i := by unfold R; linarith [(Nat.cast_nonneg (α := ℝ) i)]
  choose Y hy E he hd hm using fun i => hf (R i ^ γ)
    (Real.rpow_pos_of_pos (by linarith [hr i]) γ)
  let X i := R i * Y i
  have hx (i : ℕ) : Y i ≤ X i :=
    le_mul_of_one_le_left (by linarith [hy i]) (hr i)
  refine ⟨γ, X, E, by unfold γ; linarith, ?_, fun i =>
    ⟨(hy i).trans (hx i), he i, fun x h => (hd i x h).trans (hx i), ?_⟩⟩
  · apply tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ)) _ tendsto_natCast_atTop_atTop
    intro i
    apply le_trans (b := R i)
    · unfold R
      linarith
    exact le_mul_of_one_le_right (by linarith [hr i]) (by linarith [hy i])
  · unfold X
    rw [Real.mul_rpow (by linarith [hr i] : 0 ≤ R i) (by linarith [hy i] : 0 ≤ Y i)]
    exact (hm i).le

/-- The finite-set formulation also proves finiteness of the full count. -/
theorem PointBound.finite (h : PointBound disc AllPoints β) {X : ℝ} (hx : 2 ≤ X) :
    {x | (disc x : ℝ) ≤ X}.Finite := by
  obtain ⟨C, _, hC⟩ := h 1 one_pos
  by_contra hinf
  obtain ⟨n,hn⟩ := exists_nat_gt (C * X^(β+1))
  obtain ⟨A,ha,hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have he := hC X hx A trivial (fun _ hm => ha hm)
  rw [hcard] at he
  exact hn.not_ge he

/-- Closed points of bounded discriminant, once per point. -/
def points (h : PointBound disc AllPoints β) (X : ℝ) : Finset P :=
  (h.finite (show 2 ≤ max 2 X from le_max_left _ _)).toFinset

@[simp] theorem mem_points (h : PointBound disc AllPoints β) {X : ℝ} (hx : 2 ≤ X)
    {x : P} : x ∈ points h X ↔ (disc x : ℝ) ≤ X := by
  simp [points, max_eq_right hx]

/-- Uniform power upper bound with arbitrarily small additive loss. -/
def Upper (M : ℝ → ℝ) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → M X ≤ C * X^(β+ε)

/-- Uniform lower bound by a fixed positive multiple, for all large X. -/
def Lower (M : ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X^β ≤ M X

theorem PointBound.upper (h : PointBound disc AllPoints β) :
    Upper (fun X => ((points h X).card : ℝ)) β := by
  intro ε hε
  obtain ⟨C,hc,hC⟩ := h ε hε
  exact ⟨C,hc, fun X hx => hC X hx _ trivial (fun _ hm => (mem_points h hx).mp hm)⟩

theorem Upper.mono {M N : ℝ → ℝ} (h : Upper M β) (hm : ∀ X, 2 ≤ X → N X ≤ M X) :
    Upper N β := by
  intro ε hε
  obtain ⟨C,hc,hC⟩ := h ε hε
  exact ⟨C,hc, fun X hx => (hm X hx).trans (hC X hx)⟩

/-- A coefficient inequality follows from an inequality with a bounded
additive error on any family with unbounded logarithmic scale. -/
theorem linear_coeff_le {X : ℕ → ℝ} (hx : Tendsto X atTop atTop)
    {a b C : ℝ} (h : ∀ᶠ i in atTop, a * Real.log (X i) ≤ b * Real.log (X i) + C) :
    a ≤ b := by
  by_contra! hab
  obtain ⟨i, hi, hi'⟩ :=
    (h.and ((Real.tendsto_log_atTop.comp hx).eventually_gt_atTop (C / (a-b)))).exists
  have hlt : C < (a-b) * Real.log (X i) := (div_lt_iff₀' (sub_pos.mpr hab)).mp hi'
  linarith

/-- The fixed exceptional sets and constants may vary arbitrarily with the
product length. Only the coefficient of the support parameter must be fixed
before the product length is chosen. -/
theorem amortize {X : ℕ → ℝ} (hx : Tendsto X atTop atTop)
    {r n d N : ℕ} {C₁ α lam μ b c : ℝ}
    (h : ∀ s : ℕ, 2 ≤ s → ProductBound X s r n d N C₁ α lam μ (s*b+c)) :
    lam + ((r : ℝ)/n) * α ≤ b := by
  by_contra! hbad
  have hd := sub_pos.mpr hbad
  let cost := c + 1 + ((d : ℝ)+1)*C₁ + ((N : ℝ)+1)*μ + lam
  obtain ⟨s, hs⟩ := exists_nat_gt (cost / (lam + ((r : ℝ)/n)*α - b))
  have hlt : cost < ((s+2 : ℕ) : ℝ) * (lam + ((r : ℝ)/n)*α - b) := by
    apply (div_lt_iff₀ hd).mp
    exact hs.trans_le (by norm_cast; omega)
  obtain ⟨C, hC⟩ := h (s+2) (by omega)
  have he := linear_coeff_le hx hC
  unfold cost at hlt
  linarith

/-- The cardinality exponent plus the retained canonical height per site
cannot exceed the coefficient of the part charged separately for each site.
The common charge c may be nonzero even when b is zero. -/
theorem positive_height_bound {X : ℕ → ℝ} (hx : Tendsto X atTop atTop)
    {r n : ℕ} {α γ b c : ℝ} (hγ : 0 < γ)
    (h : ∀ lam μ : ℝ, 0 < lam → lam < μ → μ < γ →
      ∃ (d N : ℕ) (C₁ : ℝ), ∀ s : ℕ, 2 ≤ s →
        ProductBound X s r n d N C₁ α lam μ (s*b+c)) :
    γ + ((r : ℝ)/n) * α ≤ b := by
  by_contra! hbad
  have hlt : max 0 (b - ((r : ℝ)/n) * α) < γ :=
    max_lt hγ (by linarith)
  obtain ⟨lam,hl,hg⟩ := exists_between hlt
  obtain ⟨μ,hlμ,hμ⟩ := exists_between hg
  obtain ⟨d,N,C₁,hp⟩ := h lam μ (lt_of_le_of_lt (le_max_left _ _) hl) hlμ hμ
  have hcost := amortize hx hp
  linarith [(le_max_right _ _).trans_lt hl]

end BeyondBox.NewPoints
