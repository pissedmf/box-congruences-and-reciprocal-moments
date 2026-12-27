module

public import BeyondBox.TwistRank.Quotient
public import BeyondBox.TwistRank.Graphs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Counting exceptional curves in the coincidence variety
-/

@[expose] public section

noncomputable section

open Filter Asymptotics Finset
open scoped Classical

namespace BeyondBox.TwistRank

variable {Y : Type*}

/-- In an unbranched chart, a graph with linear projections gives a
square in the rational function field. The last implication just
recognizes a graph belonging to the permitted equivalences. -/
def LinearGraph (good : Prop) : Prop :=
  ∃ F G u v : Polynomial ℚ, Squarefree F ∧ Squarefree G ∧ IsCoprime u v ∧
    F * u ^ 2 = G * v ^ 2 ∧ (∀ a : ℚ, a ≠ 0 → G = Polynomial.C (a ^ 2) * F → good)

theorem LinearGraph.good {p : Prop} (h : LinearGraph p) : p := by
  obtain ⟨F, G, u, v, hF, hG, huv, h, hg⟩ := h
  obtain ⟨a, ha, h'⟩ := square_ratio_constant F G u v hF hG huv h
  exact hg a ha h'

/-- Positive-genus components and constant projections are included in
the polylogarithmic set. The remaining nonlinear rational components
are parametrized using nonnegative numerators and denominators, with
the finite list of charts also recording signs. -/
structure CurveData (Y : Type*) (locus good : Y → Prop) (H : Y → ℝ) where
  fixed : ℝ → Finset Y
  power : ℕ
  small : count fixed =O[atTop] fun P => (Real.log P) ^ power
  charts : Finset ℕ
  value : ℕ → (ℕ × ℕ) → Y
  C : ℝ
  pos : 0 < C
  cover : ∀ y, locus y → (∀ P, H y ≤ P → y ∈ fixed P) ∨
    (∃ i ∈ charts, ∃ a b : ℕ, value i (a,b) = y ∧
      (a : ℝ)^2 ≤ C * H y ∧ (b : ℝ)^2 ≤ C * H y) ∨ LinearGraph (good y)

namespace CurveData

variable {locus good : Y → Prop} {H : Y → ℝ} (U : CurveData Y locus good H)

def params (P : ℝ) := range (⌊Real.sqrt (U.C * P)⌋₊ + 1)

def rational (P : ℝ) := U.charts.biUnion fun i =>
  ((U.params P) ×ˢ (U.params P)).image (U.value i)

theorem contains (y : Y) (hy : locus y) (hg : ¬good y) (P : ℝ) (hp : H y ≤ P) :
    y ∈ U.fixed P ∪ U.rational P := by
  rcases U.cover y hy with h | ⟨i, hi, a, b, he, ha, hb⟩ | h
  · exact mem_union_left _ (h P hp)
  · have aux (n : ℕ) (hn : (n : ℝ)^2 ≤ U.C * H y) : n ∈ U.params P :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Real.le_sqrt_of_sq_le
        (hn.trans (mul_le_mul_of_nonneg_left hp U.pos.le)))))
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_image.mpr
      ⟨(a,b),mem_product.mpr ⟨aux _ ha, aux _ hb⟩, he⟩⟩)
  · exact (hg h.good).elim

theorem linear : count U.rational =O[atTop] fun P => P := by
  apply IsBigO.of_bound ((U.charts.card : ℝ) * (2*U.C+2))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with P hP
  rw [Real.norm_eq_abs, abs_of_nonneg (count_nonneg _ _), Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ P), mul_assoc]
  have hle : #(U.rational P) ≤ #U.charts * (#(U.params P) * #(U.params P)) := by
    refine card_biUnion_le_card_mul _ _ _ ?_
    intro i _
    exact card_image_le.trans (card_product ..).le
  refine le_trans (Nat.cast_le.mpr hle) ?_
  rw [Nat.cast_mul, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hC := U.pos
  have hsq := Real.sq_sqrt (show 0 ≤ U.C * P from mul_nonneg hC.le (by linarith))
  have hf := Nat.floor_le (Real.sqrt_nonneg (U.C * P))
  simp only [params, card_range, Nat.cast_add, Nat.cast_one]
  have hn : (0 : ℝ) ≤ ⌊Real.sqrt (U.C * P)⌋₊ := by positivity
  nlinarith [sq_nonneg ((⌊Real.sqrt (U.C * P)⌋₊ : ℝ) - 1)]

theorem polylog : count U.fixed =O[atTop] fun P => P := by
  refine U.small.trans ?_
  simpa only [Real.rpow_natCast, Real.rpow_one] using
    (isLittleO_log_rpow_rpow_atTop (U.power : ℝ) (show (0 : ℝ) < 1 by norm_num)).isBigO

end CurveData
end BeyondBox.TwistRank
