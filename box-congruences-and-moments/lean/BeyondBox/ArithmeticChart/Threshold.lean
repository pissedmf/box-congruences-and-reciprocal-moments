module

public import BeyondBox.ArithmeticChart.Fibres
public import BeyondBox.ArithmeticChart.Sharp

/-!
# The critical size for the product of a fixed number of bounded-doubling sets
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {r : ℕ} {D : Fin r → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {pairs : Datum → Prop} {C : Fin r → ℝ} {K ε : ℝ}

theorem critical_volume {p : ℕ} [Fact p.Prime] (hr : 0 < r)
    (S : Fin r → Finset (ZMod p)) (h : ∀ i, ((S i).card : ℝ) ≤ (p:ℝ)^((r:ℝ)⁻¹)) :
    ((box S).card : ℝ) ≤ p := by
  rw [card_box,Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,← Real.rpow_mul_natCast (by positivity),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'),Real.rpow_one]

theorem critical_products (hr : 0 < r) (hV : Truncated pairs)
    (hm : (single (rect_window (Fin r))).Realizations pairs D (Fintype.card (Fin r) + 1))
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles (Fin r)) C K) (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Fin r → Finset (ZMod p)),
      (∀ i, (S i).Nonempty) → (∀ i, smallDoubling (S i) K) →
      (∀ i, ((S i).card : ℝ) ≤ (p:ℝ)^((r:ℝ)⁻¹)) → ∀ c : ZMod p, c ≠ 0 →
      ((BoxMoments.fibre (box S) (fun x => ∏ i, x i) c).card : ℝ) ≤ B * ((box S).card : ℝ)^ε := by
  obtain ⟨B,hB,h'⟩ := product_estimate hV hm hc h he
  refine ⟨B,hB,?_⟩
  intro p hp S hn hs hv c hu
  have hM := critical_volume hr S hv
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  simpa only [max_eq_left ((div_le_one hp').mpr hM),mul_one] using h' p S hn hs c hu

end BeyondBox.ArithmeticChart
