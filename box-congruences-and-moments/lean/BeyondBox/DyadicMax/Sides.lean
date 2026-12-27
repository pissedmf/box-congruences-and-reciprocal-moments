module

public import BeyondBox.DyadicMax.Lists
public import BeyondBox.DyadicMax.Simultaneous
public import BeyondBox.MovingDimension.Signed

/-!
# Applying the joint maximal result to both one-sided arc counts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open MeasureTheory Filter Pairs.Spectrum SelbergArc MovingDimension

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ} {μ κ K t β c y : ℝ}

/-- Both one-sided half-open counts, with the exact finite cardinality as mass. -/
def sideCounter (s : ℕ → Finset ι) (ξ : ι → ℝ) (hs : Monotone s) (h₀ : s 0 = ∅) :
    Counter Bool where
  mass n := (s n).card
  count z n p y := side s ξ y z n p
  nonneg _ := Nat.cast_nonneg _
  mass_zero := by simp [h₀]
  empty _ _ _ := by simp [side, h₀, SelbergArc.count]
  at_zero _ _ _ := by simp [side, SelbergArc.count]
  good _ _ _ := count_good _ _ _ _
  mono z n y := fun _ _ _ _ h => side_mono hs ξ y z le_rfl h

/-- The cell on the negative side is read from right to left. -/
def offset (z : Bool) (u v : ℝ) : ℝ := if z then -(u+v) else u

theorem side_increment (s : ℕ → Finset ι) (ξ : ι → ℝ) (z : Bool)
    (n : ℕ) (y : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : u+v ≤ 1/2) :
    side s ξ y z n (u+v) - side s ξ y z n u = count (s n) ξ y (offset z u v) v := by
  cases z
  · have h := count_add hu (show u ≤ u+v by linarith) (by linarith) (s n) ξ y
    simp only [sub_zero, add_sub_cancel_left] at h
    simp only [side, left, offset, Bool.false_eq_true, ↓reduceIte]
    linarith
  · have h := count_add (show -(u+v) ≤ -u by linarith) (show -u ≤ 0 by linarith)
      (by linarith) (s n) ξ y
    rw [zero_sub, neg_neg, show -u - -(u+v) = v by ring, zero_sub, neg_neg] at h
    simp only [side, left, offset, ↓reduceIte]
    linarith

theorem slice_eq_arc (hs : Monotone s) (h₀ : s 0 = ∅) (z : Bool)
    (n : ℕ) (y : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : u+v ≤ 1/2) :
    (sideCounter s ξ hs h₀).slice z u v n y =
      count (s n) ξ y (offset z u v) v - ((s n).card:ℝ)*v := by
  exact congrArg (· - ((s n).card:ℝ)*v) (side_increment s ξ z n y hu hv hh)

/-- All one-sided widths, with a single set of admissible centers. -/
def SideRates (s : ℕ → Finset ι) (ξ : ι → ℝ) (μ K y : ℝ) : Prop :=
  ∀ t β c : ℝ, 0 < t → 0 < β → admissible μ t β → 0 < c →
    ∀ᶠ n : ℕ in atTop, ∀ z : Bool, ∀ p : ℝ, c * (n:ℝ)^(-t) ≤ p → p ≤ 1/2 →
      |side s ξ y z n p / (((s n).card:ℝ) * p) - 1| ≤ 4 * (K+1) * (n:ℝ)^(-β)

variable [DecidableEq ι]

theorem ListVariance.estimates (h : ListVariance s ξ μ)
    (hs : Monotone s) (h₀ : s 0 = ∅) (hμ : 2 ≤ μ) (hκ : μ < κ) :
    (sideCounter s ξ hs h₀).BlockEstimates univ (4/κ) (2/κ) := by
  intro ε hε
  obtain ⟨A,hA,hA'⟩ := h.doubled hμ hκ hε
  refine ⟨A,hA,?_⟩
  filter_upwards [hA'] with m hm z _ i hi u v hu hv hh
  have hv' : 0 ≤ v := (by positivity : 0 ≤ 1 / (scale m)^2).trans hv
  apply le_trans _ (hm i hi (offset z u v) v hv (by linarith))
  refine le_of_eq (sum_congr rfl fun k _ => congrArg Pairs.Variance.avg (funext fun y => ?_))
  rw [inc, slice_eq_arc hs h₀ z _ _ hu hv' hh, slice_eq_arc hs h₀ z _ _ hu hv' hh]
  rw [count_difference (hs (Nat.mul_le_mul_right (2^i) (Nat.le_succ k)))]

theorem ListVariance.ae_sides (h : ListVariance s ξ μ) (hs : Monotone s)
    (h₀ : s 0 = ∅) (hμ : 2 ≤ μ) (hK : 0 < K)
    (hM : ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 ≤ K * ((s n).card:ℝ)) :
    ∀ᵐ y ∂Pairs.Variance.law, SideRates s ξ μ K y := by
  filter_upwards [Counter.ae_all_rates hμ (fun _ hk => h.estimates hs h₀ hμ hk) hK hM]
    with y hy
  intro t β c ht hβ ha hc
  filter_upwards [hy t β c ht hβ ((admissible_iff hμ).mp ha) hc] with n hn z
  exact hn z (mem_univ _)

end BeyondBox.DyadicMax
