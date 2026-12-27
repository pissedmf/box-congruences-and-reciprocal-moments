module

public import BeyondBox.Hooley.Global
public import BeyondBox.MovingObstruction.Reduced

/-!
# Upper estimates at every center from the published inputs
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.Hooley

open Size

/-! ## The passage from the published sequence theorem to finite weights -/

section

open Sieve

/-- Chan–Koymans–Pagano–Sofos, Theorem 1.9, for the sequence of positive integers,
density 1/d, positive growth allowance a, and equal distribution exponents.
The mass parameter and the weights may vary with the real parameter T. -/
def Families : Prop :=
  ∀ f : ℕ → ℝ, Admissible f → ∀ a ξ : ℝ, 1 ≤ a → 0 < ξ → ξ < 1 →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ → ℝ, ∀ B : ℝ → ℕ, ∀ χ : ℝ → ℕ → ℝ,
  (∀ T : ℝ, 1 ≤ T → 1 ≤ M T) →
  (∀ T : ℝ, 1 ≤ T → (B T:ℝ) ≤ (M T)^a) →
  (∀ T : ℝ, 1 ≤ T → ∀ i : ℕ, 0 ≤ χ T i) →
  Tendsto (fun T => ∑ i ∈ segmentN (B T), χ T i) atTop atTop →
  (∀ T : ℝ, 1 ≤ T → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (M T)^ξ →
    |(∑ i ∈ segmentN (B T), if d ∣ i then χ T i else 0) - M T/d| ≤ (M T)^(1-ξ)) →
  ∀ T : ℝ, 1 ≤ T → (∑ i ∈ segmentN (B T), χ T i * f i) ≤
    C * M T * (density ⌊M T⌋₊ * ∑ i ∈ segmentN ⌊M T⌋₊, f i / i)

/-- A single prescribed finite weight is put at T = 1. For T > 1 the ordinary
initial interval has an absolute divisibility discrepancy at most one. -/
theorem Families.finite (h : Families) : CKPS := by
  intro f hf a ξ ha hξ hs
  obtain ⟨C,hC,h⟩ := h f hf a ξ ha hξ hs
  refine ⟨C,hC,?_⟩
  intro Y hy B hb χ hχ hl
  let M (T : ℝ) : ℝ := if T = 1 then Y else ⌊T⌋₊
  let R (T : ℝ) : ℕ := if T = 1 then B else ⌊T⌋₊
  let w (T : ℝ) (i : ℕ) : ℝ := if T = 1 then χ i else 1
  have hfloor (T : ℝ) (ht : 1 ≤ T) : (1:ℝ) ≤ ⌊T⌋₊ := by
    exact_mod_cast (show 1 ≤ ⌊T⌋₊ from Nat.le_floor (by simpa using ht))
  have hm (T : ℝ) (ht : 1 ≤ T) : 1 ≤ M T := by
    unfold M
    split
    · linarith
    exact hfloor T ht
  have hr (T : ℝ) (ht : 1 ≤ T) : (R T:ℝ) ≤ (M T)^a := by
    by_cases ht' : T = 1
    · simpa only [M,R,ite_eq_left ht'] using hb
    simp only [M,R,ite_eq_right ht']
    exact (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le (hfloor T ht) ha)
  have hw (T : ℝ) (_ : 1 ≤ T) (i : ℕ) : 0 ≤ w T i := by
    unfold w
    split
    · exact hχ i
    exact zero_le_one
  have ht : Tendsto (fun T => ∑ i ∈ segmentN (R T), w T i) atTop atTop := by
    have hu : Tendsto (fun T : ℝ => (⌊T⌋₊:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    simp [R,w,hT.ne',segment_card]
  have hd (T : ℝ) (ht : 1 ≤ T) (d : ℕ) (hp : 0 < d) (hd' : (d:ℝ) ≤ (M T)^ξ) :
      |(∑ i ∈ segmentN (R T), if d ∣ i then w T i else 0) - M T/d| ≤ (M T)^(1-ξ) := by
    by_cases ht' : T = 1
    · simp only [M,R,w,ite_eq_left ht'] at hd' ⊢
      exact hl d hp hd'
    simp only [M,R,w,ite_eq_right ht',sum_boole]
    exact (Size.discrepancy hp ⌊T⌋₊).trans (one_le_rpow (hfloor T ht) (by linarith))
  simpa only [M,R,w,ite_eq_left (rfl : (1:ℝ) = 1)] using h M R w hm hr hw ht hd 1 le_rfl

end

/-! ## The product and quadratic lists with all endpoint conventions -/

section

open BeyondBox.MovingObstruction

variable {α t A B C c : ℝ} {n : ℕ}

theorem rectangle_subset (hA : A ≤ C) (hB : B ≤ C) (P : ℕ → Prop) (n : ℕ) :
    Limit.rect P n A B ⊆ chosen P ⌊C*n⌋₊ := by
  rintro ⟨i,j⟩ hv
  obtain ⟨⟨hi,hi'⟩,⟨hj,hj'⟩,hp⟩ := Limit.mem_rect.mp hv
  refine mem_filter.mpr ⟨mem_box.mpr ⟨⟨hi,hi'.trans ?_⟩,hj,hj'.trans ?_⟩,hp⟩
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))

theorem pairs_le (hC : 2 ≤ C) (P : ℕ → Prop) (hn : 0 < n) :
    (Limit.pairs P n).card ≤ (chosen P ⌊C*n⌋₊).card := by
  rw [Limit.bijection P hn]
  have hm : 2*n ≤ ⌊C*n⌋₊ := Nat.le_floor (by
    push_cast
    exact mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
  apply card_le_card
  rintro ⟨i,j⟩ hv
  obtain ⟨hi,hj,hu,_,hp⟩ := (Limit.mem_equal hn).mp hv
  exact mem_filter.mpr ⟨mem_box.mpr ⟨⟨hi,by omega⟩,by omega,by omega⟩,hp⟩

/-- Equation (upperirr) for both lists, simultaneously, with any fixed multiple of
the cutoff. The upper bound also holds without imposing p ≤ 1. -/
theorem both_lists (mean : Mean) (sieve : CKPS) (hi : Irrational α) (ht : 0 < t)
    (h : t < criticalScale α) (hc : 0 < c) (A B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ u p : ℝ, c*(n:ℝ)^(-t) ≤ p →
      ∀ P : ℕ → Prop, Limit.ArcTest α u p P →
      ((Limit.rect P n A B).card:ℝ) ≤ K * (n:ℝ)^2 * p * loss n ∧
      ((Limit.pairs P n).card:ℝ) ≤ K * (n:ℝ)^2 * p * loss n := by
  let C := max 2 (max A B)
  have hC : 2 ≤ C := le_max_left _ _
  have hA : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hB : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K,hK,hS⟩ := irrational_all mean sieve hi ht h hc (by linarith : 1 ≤ C)
  refine ⟨K,hK,?_⟩
  intro n hn u p hp P hP
  have hh := hS n hn u p hp P hP.excludes
  exact ⟨(Nat.cast_le.mpr (card_le_card (rectangle_subset hA hB P n))).trans hh,
    (Nat.cast_le.mpr (pairs_le hC P hn)).trans hh⟩

/-- The upper estimate at zero, exponent 11/10, for an arbitrary fixed positive radius. -/
theorem at_zero (mean : Mean) (sieve : CKPS) (hi : Irrational α)
    (h : Limit.exponent α = (2:ℝ)) {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      ((Limit.pairs (fun w => ∃ z : ℤ, |α*w-z| ≤ s*(n:ℝ)^(-(11/10:ℝ))) n).card:ℝ) ≤
        K * (n:ℝ)^(9/10:ℝ) * loss n := by
  have ht : (11/10:ℝ) < criticalScale α := by
    unfold criticalScale
    rw [h,ite_eq_right (EReal.coe_ne_top _),EReal.toReal_coe]
    norm_num
  obtain ⟨K,hK,hS⟩ := both_lists mean sieve hi (by norm_num : (0:ℝ) < 11/10) ht
    (by positivity : 0 < 2*s) 1 1
  refine ⟨K*(2*s),by positivity,?_⟩
  intro n hn'
  let R := s*(n:ℝ)^(-(11/10:ℝ))
  have hp : 2*s*(n:ℝ)^(-(11/10:ℝ)) ≤ 2*R := by unfold R; rw [mul_assoc]
  have he := (hS n hn' (-R) (2*R) hp _ (Limit.on_closed _ _ _)).2
  refine le_trans ?_ (he.trans_eq ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card
    rintro ⟨i,j⟩ hv
    obtain ⟨hi,hj,hu,z,hz⟩ := Limit.mem_pairs.mp hv
    have hz' : |α*((j^2-i^2:ℕ):ℝ)-z| ≤ R := hz
    rw [abs_le] at hz'
    exact Limit.mem_pairs.mpr ⟨hi,hj,hu,z,hz'.1,by linarith [hz'.2]⟩
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [show (9/10:ℝ) = 2 + -(11/10:ℝ) by norm_num,rpow_add hp',rpow_two]
  unfold R
  ring

/-- B08's two upper bounds from the published inputs, using the irrationality
exponent defined via reduced fractions and any fixed positive cutoff factor. -/
theorem upper (mean : Mean) (family : Families) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hC : 1 ≤ C) :
    (∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 1 ≤ n → ∀ q k : ℕ, ∀ a z : ℤ,
      0 < q → IsCoprime a (q:ℤ) → (q:ℝ) ≤ (n:ℝ)^(2-δ) → (n:ℝ)^η ≤ k →
      Targets.block a z q ⌊C*n⌋₊ ⌊C*n⌋₊ k ≤ L * (n:ℝ)^2 * ((k:ℝ)/q) * loss n) ∧
    ∀ α t c A B : ℝ, Irrational α → 0 < t →
      t < (if reducedExponent α = ⊤ then 0 else 2 / ((reducedExponent α).toReal - 1)) →
      0 < c → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ u p : ℝ, c*(n:ℝ)^(-t) ≤ p →
        ∀ P : ℕ → Prop, Limit.ArcTest α u p P →
        ((Limit.rect P n A B).card:ℝ) ≤ K * (n:ℝ)^2 * p * loss n ∧
        ((Limit.pairs P n).card:ℝ) ≤ K * (n:ℝ)^2 * p * loss n := by
  refine ⟨consecutive_all mean family.finite hη hδ hC,?_⟩
  intro α t c A B hi ht h hc
  have hs : t < criticalScale α := by
    rw [criticalScale,exponent_eq_reduced hi]
    exact h
  exact both_lists mean family.finite hi ht hs hc A B

end

end BeyondBox.Hooley
