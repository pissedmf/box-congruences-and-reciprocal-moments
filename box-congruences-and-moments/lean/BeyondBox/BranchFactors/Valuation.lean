module

public import BeyondBox.BranchFactors.Precision
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Congruence precision for every individual branch valuation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem stable_valuation {x y : ℤ_[p]} (hx : x ≠ 0)
    (hl : x.valuation < k) (h : ‖y-x‖ ≤ radius p k) :
    y ≠ 0 ∧ y.valuation = x.valuation := by
  have hlt : radius p k < ‖x‖ :=
    lt_of_not_ge fun ht => not_le.mpr hl ((x.norm_le_pow_iff_le_valuation hx k).mp ht)
  have he : ‖y‖ = ‖x‖ :=
    Padic.norm_eq_of_norm_sub_lt_right (z1 := (y:ℚ_[p])) (z2 := (x:ℚ_[p])) (h.trans_lt hlt)
  have hy : y ≠ 0 := norm_pos_iff.mp (by rw [he]; exact norm_pos_iff.mpr hx)
  refine ⟨hy,le_antisymm ?_ ?_⟩
  · apply (x.norm_le_pow_iff_le_valuation hx _).mp
    rw [← he]
    exact (y.norm_eq_zpow_neg_valuation hy).le
  · apply (y.norm_le_pow_iff_le_valuation hy _).mp
    rw [he]
    exact (x.norm_eq_zpow_neg_valuation hx).le

variable {ι σ : Type*} [Fintype ι]

theorem stable_factors {f g : ι → ℤ_[p]} (hf : ∏ i, f i ≠ 0)
    (hk : (∏ i, f i).valuation < k) (h : ∀ i, (p:ℤ_[p])^k ∣ g i - f i) :
    ∀ i, g i ≠ 0 ∧ (g i).valuation = (f i).valuation := by
  intro i
  have hd := dvd_prod_of_mem f (mem_univ i)
  have hn : f i ≠ 0 := ne_zero_of_dvd_ne_zero hf hd
  have hv : (f i).valuation ≤ (∏ j, f j).valuation := by
    apply ((∏ j, f j).mem_span_pow_iff_le_valuation hf _).mp
    rw [Ideal.mem_span_singleton]
    have hq := ((f i).mem_span_pow_iff_le_valuation hn _).mpr (le_refl (f i).valuation)
    rw [Ideal.mem_span_singleton] at hq
    exact hq.trans hd
  apply stable_valuation hn (hv.trans_lt hk)
  exact ((g i - f i).norm_le_pow_iff_mem_span_pow k).mpr
    (Ideal.mem_span_singleton.mpr (h i))

/-- Coordinate congruence implies congruence of every integral branch value. -/
theorem values_congr (F : MvPolynomial σ ℤ) {x y : σ → ℤ_[p]}
    (h : ∀ j, (p:ℤ_[p])^k ∣ y j - x j) :
    (p:ℤ_[p])^k ∣ F.eval₂ (Int.castRingHom _) y - F.eval₂ (Int.castRingHom _) x := by
  let I : Ideal ℤ_[p] := Ideal.span {(p:ℤ_[p])^k}
  let π := Ideal.Quotient.mk I
  have he : π ∘ y = π ∘ x := funext fun j =>
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mpr (Ideal.mem_span_singleton.mpr (h j))
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mp
  rw [MvPolynomial.eval₂_comp_left,MvPolynomial.eval₂_comp_left,he]

theorem branch_precision (F : ι → MvPolynomial σ ℤ) {x y : σ → ℤ_[p]}
    (hx : (∏ i, (F i).eval₂ (Int.castRingHom _) x) ≠ 0)
    (hk : (∏ i, (F i).eval₂ (Int.castRingHom _) x).valuation < k)
    (h : ∀ j, (p:ℤ_[p])^k ∣ y j - x j) :
    ∀ i, (F i).eval₂ (Int.castRingHom _) y ≠ 0 ∧
      ((F i).eval₂ (Int.castRingHom _) y).valuation =
      ((F i).eval₂ (Int.castRingHom _) x).valuation :=
  stable_factors hx hk (fun i => values_congr (F i) h)

end BeyondBox.BranchFactors
