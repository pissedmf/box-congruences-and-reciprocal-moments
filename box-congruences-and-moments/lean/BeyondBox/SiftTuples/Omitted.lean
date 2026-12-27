module

public import BeyondBox.SiftTuples.Intervals
public import BeyondBox.SiftTuples.Powers
public import BeyondBox.SiftTuples.Geometric

/-!
# Cost of the primes omitted because they divide the cofactor or the shift
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

theorem density_positive {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) : 0 < density P := by
  refine prod_pos fun p h => ?_
  exact sub_pos.mpr ((prime_reciprocal (hp p h)).2.trans_lt (by norm_num))

theorem density_anti {P S : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hs : S ⊆ P) :
    density P ≤ density S := by
  exact prod_le_prod_of_subset_of_le_one₀ hs
    (fun p h => sub_nonneg.mpr (prime_rate (hp p h)).2)
    (fun p h _ => sub_le_self _ (prime_rate (hp p h)).1)

theorem density_lower {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    1 - (∑ p ∈ P, 1 / (p:ℝ)) ≤ density P := by
  induction P using Finset.induction_on with
  | empty => simp [density]
  | @insert p P h ih =>
    obtain ⟨hpr, hP⟩ := (forall_mem_insert _ _ _).mp hp
    have h₀ := prime_rate hpr
    rw [sum_insert h, density, prod_insert h]
    have h₁ : 0 ≤ (∑ p ∈ P, 1 / (p:ℝ)) := by positivity
    exact le_trans (by nlinarith [mul_nonneg h₀.1 h₁])
      (mul_le_mul_of_nonneg_left (ih hP) (sub_nonneg.mpr h₀.2))

theorem divisor_count {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {d r : ℕ} (hd : 0 < d) (hb : d < 2 ^ r) (hdiv : ∀ p ∈ P, p ∣ d) :
    P.card < r := by
  have hg : (∏ p ∈ P, p) ∣ d := by
    simpa using (extra_iff hp hd.ne' one_ne_zero).mp
      ⟨one_dvd _, fun p h => by simpa using hdiv p h⟩
  have hc : 2 ^ P.card ≤ ∏ p ∈ P, p := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p h => (hp p h).two_le
  by_contra! h
  exact hb.not_ge ((Nat.pow_le_pow_right (by decide : 1 ≤ 2) h).trans
    (hc.trans (Nat.le_of_dvd hd hg)))

theorem omitted_bound {P D : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hD : D ⊆ P)
    {c : ℕ} (hc : 0 < c) (hsmall : 2 * D.card ≤ c) :
    density (P.filter (· ≤ c)) / 2 ≤ density D := by
  let S := D.filter fun p => p ≤ c
  have hs : S ⊆ D := filter_subset _ _
  have h₁ : density (P.filter (· ≤ c)) ≤ density S :=
    density_anti (fun p h => hp p (mem_filter.mp h).1)
      (fun _ h => mem_filter.mpr ⟨hD (mem_filter.mp h).1, (mem_filter.mp h).2⟩)
  have hu : (∑ p ∈ D \ S, 1 / (p:ℝ)) ≤ 1/2 := by
    have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
    calc
      _ ≤ ∑ _p ∈ D \ S, 1 / (c:ℝ) := by
        refine sum_le_sum fun p h => one_div_le_one_div_of_le hc' ?_
        have hh := mem_sdiff.mp h
        have hx : c < p := lt_of_not_ge fun hg => hh.2 (mem_filter.mpr ⟨hh.1,hg⟩)
        exact_mod_cast hx.le
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ hc' (by norm_num),
          mul_comm, one_mul]
        exact_mod_cast (Nat.mul_le_mul_left 2 (card_le_card sdiff_subset)).trans hsmall
  have h₂ : 1/2 ≤ density (D \ S) := by
    refine le_trans ?_ (density_lower (fun p h => hp p (hD (mem_sdiff.mp h).1)))
    linarith
  have h₄ : density D = density (D \ S) * density S :=
    (prod_sdiff hs).symm
  rw [h₄, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul h₂ h₁
    (density_positive (fun p h => hp p (mem_filter.mp h).1)).le ((by norm_num : (0:ℝ) ≤ 1/2).trans h₂)

end BeyondBox.SiftTuples
