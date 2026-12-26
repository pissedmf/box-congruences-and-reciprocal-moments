module

public import BeyondBox.Dimension.Distribution

/-!
# Hausdorff bounds from finite families repeated along infinitely many scales
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Grids
namespace Cantor

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

open MeasureTheory
variable {E : Set ℝ} {s c σ ρ : ℝ}

open Metric

theorem cover_null {ι : Type*} (S : ℕ → Finset ι) (U : ℕ → ι → Set ℝ)
    {r c : ℕ → ℝ} (hs : 0 < s) (hr : Tendsto r atTop (𝓝 0))
    (hc : Summable c) (hn : ∀ n, 0 ≤ c n)
    (hh : ∀ᶠ n : ℕ in atTop, 0 ≤ r n ∧
      (∀ i ∈ S n, ediam (U n i) ≤ ENNReal.ofReal (r n)) ∧
      ((S n).card:ℝ)*(r n)^s ≤ c n)
    (he : ∀ x ∈ E, ∃ᶠ n : ℕ in atTop, ∃ i ∈ S n, x ∈ U n i) :
    μH[s] E = 0 := by
  let f := fun n => ENNReal.ofReal (c n)
  have ht : ∑' n, f n ≠ ⊤ := by
    unfold f
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hc]
    exact ENNReal.ofReal_ne_top
  have hu := ENNReal.tendsto_sum_nat_add f ht
  have hd := ENNReal.tendsto_ofReal hr
  rw [ENNReal.ofReal_zero] at hd
  let I := fun n : ℕ => Σ k : ℕ, ↥(S (k+n))
  let V := fun (n : ℕ) (i : I n) => U (i.1+n) i.2
  have hv : ∀ n, E ⊆ ⋃ i, V n i := by
    intro n x h
    obtain ⟨m,hm,i,hi,hx⟩ := frequently_atTop.mp (he x h) n
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact Set.mem_iUnion.mpr ⟨⟨k,⟨i,hi⟩⟩,hx⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  have h₁ : ∀ᶠ n : ℕ in atTop, ∀ i : I n, ediam (V n i) ≤
      ⨆ k : ℕ, ENNReal.ofReal (r (k+n)) := by
    filter_upwards [eventually_ge_atTop N] with n hn i
    exact le_iSup_of_le i.1 ((hN _ (show N ≤ i.1+n by omega)).2.1 _ i.2.property)
  have h₂ : Tendsto (fun n => ⨆ k : ℕ, ENNReal.ofReal (r (k+n))) atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun a ha => False.elim (ha.not_ge bot_le),?_⟩
    intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hb))
    filter_upwards [eventually_ge_atTop m] with n hn
    exact lt_of_le_of_lt (iSup_le fun k => (hm (k+n) (by omega)).le) hb'
  refine le_bot_iff.mp ((Measure.hausdorffMeasure_le_liminf_tsum s E _ h₂ V h₁
    (Eventually.of_forall hv)).trans ((liminf_le_liminf ?_).trans_eq hu.liminf_eq))
  filter_upwards [eventually_ge_atTop N] with n h
  change (∑' i : I n, ediam (V n i)^s) ≤ ∑' k, f (k+n)
  rw [tsum_sigma']
  refine tsum_le_tsum fun k => ?_
  obtain ⟨hr',hi,hc'⟩ := hN (k+n) (by omega)
  rw [tsum_fintype]
  refine (sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hi i.val i.property) hs.le).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,ENNReal.ofReal_rpow_of_nonneg hr' hs.le,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hc'

end Cantor

end Correlation

end BeyondBox.Pairs
