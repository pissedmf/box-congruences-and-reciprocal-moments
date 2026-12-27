module

public import BeyondBox.PowerProbability.Exponents
public import BeyondBox.PowerProbability.Averaging

/-!
# Summing pairwise errors by reduced ratios
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

def ratio (n m : ℕ) : ℕ × ℕ := (n / Nat.gcd n m, m / Nat.gcd n m)

def ratioCost (n m : ℕ) := halfMass (ratio n m).1 * halfMass (ratio n m).2

private theorem ratio_first (n m : ℕ) : (ratio n m).1 * Nat.gcd n m = n :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

private theorem ratio_second (n m : ℕ) : (ratio n m).2 * Nat.gcd n m = m :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

private theorem ratio_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    0 < (ratio n m).1 ∧ 0 < (ratio n m).2 := by
  exact ⟨Nat.pos_of_dvd_of_pos ⟨_, (ratio_first _ _).symm⟩ hn,
    Nat.pos_of_dvd_of_pos ⟨_, (ratio_second _ _).symm⟩ hm⟩

private theorem ratio_injective {n : ℕ} (hn : 0 < n) : Function.Injective (ratio n) := by
  intro m k h
  have hpos : 0 < (ratio n k).1 :=
    Nat.pos_of_dvd_of_pos ⟨_, (ratio_first _ _).symm⟩ hn
  have hd : Nat.gcd n m = Nat.gcd n k := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [ratio_first n k, ← h, ratio_first]
  exact (ratio_second n m).symm.trans (by rw [h, hd, ratio_second])

private theorem inverse_max {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 / (max a b : ℕ) ≤ halfMass a * halfMass b := by
  have hm : (0 : ℝ) < ↑(max a b) := by positivity
  rw [← halfMass_mul, halfMass, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply (Real.sqrt_le_left hm.le).mpr
  rw [Nat.cast_mul, sq]
  exact mul_le_mul (by exact_mod_cast le_max_left a b)
    (by exact_mod_cast le_max_right a b) (by positivity) hm.le

theorem pair_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (γ : UnitAddCircle) {u : ℝ} (hu : 0 ≤ u) :
    volume.real (hit n γ (u / 2) ∩ hit m γ (u / 2)) ≤
      (u + ratioCost n m) * u := by
  have hd := Nat.gcd_pos_of_pos_left m hn
  obtain ⟨ha, hb⟩ := ratio_pos hn hm
  have hc : Nat.Coprime (ratio n m).1 (ratio n m).2 := Nat.coprime_div_gcd_div_gcd hd
  have ht := pair_reduced ha hb hd hc γ (by positivity : 0 ≤ u / 2)
  rw [ratio_first, ratio_second, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (inverse_max ha hb) _) hu)

theorem ratio_row {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {n : ℕ} (hn : 0 < n) (hns : Supported (s : Set ℕ) n)
    (t : Finset ℕ) (ht : ∀ m ∈ t, 0 < m ∧ Supported (s : Set ℕ) m) :
    ∑ m ∈ t, ratioCost n m ≤ eulerBound s ^ 2 := by
  let A := t.image fun m => (ratio n m).1
  let B := t.image fun m => (ratio n m).2
  have hA : ∑ a ∈ A, halfMass a ≤ eulerBound s := by
    apply mass_bound hs
    intro a ha
    obtain ⟨m, hm, rfl⟩ := mem_image.mp ha
    exact ⟨(ratio_pos hn (ht _ hm).1).1,
      support_of_dvd hn hns ⟨_, (ratio_first n m).symm⟩⟩
  have hB : ∑ b ∈ B, halfMass b ≤ eulerBound s := by
    apply mass_bound hs
    intro b hb
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hb
    exact ⟨(ratio_pos hn (ht _ hm).1).2,
      support_of_dvd (ht _ hm).1 (ht _ hm).2 ⟨_, (ratio_second n m).symm⟩⟩
  calc
    _ ≤ ∑ w ∈ A ×ˢ B, halfMass w.1 * halfMass w.2 := by
      refine sum_le_sum_of_injOn (ratio n) (ratio_injective hn).injOn ?_
        (fun _ _ => le_rfl) (fun _ _ _ => mul_nonneg (halfMass_nonneg _) (halfMass_nonneg _))
      intro w hw
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hw
      exact mem_product.mpr ⟨mem_image_of_mem _ hm, mem_image_of_mem _ hm⟩
    _ = (∑ a ∈ A, halfMass a) * ∑ b ∈ B, halfMass b := by
      rw [sum_product, sum_mul]
      simp only [mul_sum]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul hA hB (sum_nonneg (fun _ _ => halfMass_nonneg _))
        ((sum_nonneg (fun _ _ => halfMass_nonneg _)).trans hA)

end BeyondBox.PowerProbability
