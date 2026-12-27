module

public import BeyondBox.SquareTail.Product
public import BoxMoments.Vojta.Specialization

/-!
# The product comparison from the truncated height inequality
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open BoxMoments.Geometry Real MvPolynomial

variable {r K : ℕ} {U : ℝ → Site → Prop} {δ κ σ H C : ℝ}

/-- Geometric data of a lift to a fixed resolved product. Contacts are
read after omitting a fixed finite set. The height comparison uses
the relative logarithmic divisor and the signed single-slot corrections. -/
structure Lift (Y : FixedPair) (r K : ℕ) (H L : ℝ) (x : Fin (r+2) → Site) where
  point : InteriorPoint Y.π Y.D
  weights : Fin (r+2) → ℕ → ℕ
  localData : ∀ i, Reads (x i) (weights i)
  relative : Divisors r K x
  contacts : ∀ p ∈ Y.contacts point, ∃ i, p ∈ places (boundary (x i))
  canonical : (∑ i, (5 * log H + correction (x i) (weights i))) + relative.amount ≤
    Y.hKD point + L
  ample : Y.hA point ≤ L * log H

/-- The inverse rational chart is available on a principal open after
pulling back any proper closed exceptional locus. This is independent
of auxiliary primes. No height inequality on generic points is assumed. -/
structure Model (U : ℝ → Site → Prop) (r : ℕ) where
  Y : FixedPair
  present : BoxMoments.Vojta.Presentation Y
  K : ℕ
  L : ℝ
  pos : 0 < L
  chart : ∀ Z : Set Y.X, IsClosed Z → Z ≠ Set.univ →
    ∃ f : RingAt (3*(r+2)), f ≠ 0 ∧
      ∀ H ≥ (2:ℝ), ∀ x : Fin (r+2) → Site, (∀ i, U H (x i)) →
      eval (coordinates (r+2) x) f ≠ 0 →
      ∃ y : Lift Y r K H L x, Y.point y.point ∉ Z

namespace Lift

variable {Y : FixedPair} {x : Fin (r+2) → Site} {L : ℝ}
    (y : Lift Y r K H L x)

theorem truncated_count : Y.count y.point ≤ ∑ i, count (x i) := by
  let w (p : ℕ) (i : Fin (r+2)) := if p ∈ places (boundary (x i)) then log p else 0
  calc
    _ ≤ ∑ p ∈ Y.contacts y.point, ∑ i, w p i := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨i,hi⟩ := y.contacts p hp
      have hn (k : Fin (r+2)) (_ : k ∈ univ) : 0 ≤ w p k :=
        ite_nonneg (nonneg_log (Y.prime _ p hp)) le_rfl
      simpa [w,hi] using single_le_sum hn (mem_univ i)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      unfold w count
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
        (fun p hp _ => nonneg_log (prime_mem hp))

theorem comparison (hH : 2 ≤ H) (hC : 0 < C)
    (hc : ∀ i, ∃ q : ℕ, Conditions H κ δ σ C q (x i))
    {p q l : ℕ} (ha : Auxiliary x K p q l) {η B : ℝ} (hη : 0 ≤ η)
    (hsmall : η * L ≤ δ/4)
    (hv : Y.hKD y.point ≤ Y.count y.point + η * Y.hA y.point + B) :
    r * (log p + log q + log l) ≤
      (r+2 : ℕ) * (5 - κ - δ) * log H + δ/4 * log H +
      ((r+2 : ℕ) * (2 * log C) + B + L) := by
  have hs (i) : count (x i) - (5 * log H + correction (x i) (y.weights i)) ≤
      (5 - κ - δ) * log H + 2 * log C := by
    obtain ⟨_,h⟩ := hc i
    exact allowance (by linarith) hC h (y.localData i)
  have hsum := sum_le_sum (s := univ) fun i _ => hs i
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hsum
  have h₁ := mul_le_mul_of_nonneg_left y.ample hη
  have h₂ := mul_le_mul_of_nonneg_right hsmall (log_nonneg (by linarith : 1 ≤ H))
  linarith only [hsum, h₁, h₂, hv, y.truncated_count, y.canonical, y.relative.three ha]

end Lift

/-- Fix the polynomial before selecting the auxiliary moduli or the tuple. -/
theorem compare_product
    (v : ∀ Y : BoxMoments.Geometry.FixedPair, BoxMoments.Vojta.compatible Y → Y.inequality) (M : Model U r)
    (hδ : 0 < δ) (hC : 0 < C) (κ σ : ℝ) :
    ∃ f : RingAt (3*(r+2)), f ≠ 0 ∧ ∃ B : ℝ,
    ∀ H ≥ (2:ℝ), ∀ x : Fin (r+2) → Site, (∀ i, U H (x i)) →
      (∀ i, ∃ q, Conditions H κ δ σ C q (x i)) →
      eval (coordinates (r+2) x) f ≠ 0 →
      ∀ p q l, Auxiliary x M.K p q l →
      r * (log p + log q + log l) ≤
        (r+2 : ℕ) * (5 - κ - δ) * log H + δ/4 * log H + B := by
  obtain ⟨η,hη,hsmall⟩ := exists_rat_btwn (show 0 < δ / 4 / M.L from
    div_pos (by positivity) M.pos)
  have hη' : 0 < η := by exact_mod_cast hη
  obtain ⟨Z,hZ,hZ',B,hB⟩ := v M.Y ⟨M.present⟩ η hη'
  obtain ⟨f,hf,hload⟩ := M.chart Z hZ hZ'
  refine ⟨f,hf,(r+2 : ℕ)*(2*log C) + B + M.L,?_⟩
  intro H hH x hx hc hfx p q l ha
  obtain ⟨y,hy⟩ := hload H hH x hx hfx
  exact y.comparison hH hC hc ha hη.le ((lt_div_iff₀ M.pos).mp hsmall).le (hB y.point hy)

end BeyondBox.SquareTail
