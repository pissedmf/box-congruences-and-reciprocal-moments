module

public import BeyondBox.GranvilleCount.Jordan

/-!
# Euler factors, positivity, and invariance under square rescaling
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ArithmeticFunction.Moebius

variable {A : ℕ → ℕ → ℝ} {w B : ℝ}

theorem LocalLaw.coefficient_sum (hA : LocalLaw A)
    (hw : 0 ≤ w) (hw' : w < 1) :
    HasSum (coefficient w A) (series w (law A 1)) := by
  have hρ := hA.density zero_lt_one
  rw [hρ.series_eq hw hw']
  have h := (hρ.summable_term hw hw').hasSum.tsum_fiberwise (fun p ↦ p.1*p.2)
  exact h.congr_fun (fun n ↦ by simpa only [one_mul] using (coefficient_fiber w A 1 n).symm)

theorem LocalLaw.series_base (hA : LocalLaw A) (hw : 0 ≤ w) (hw' : w < 1)
    (hB : 0 < B) :
    series w (law A B) = B * series w (law A 1) := by
  have h := hA.density zero_lt_one
  rw [(hA.density hB).series_eq hw hw', h.series_eq hw hw',
    ← (h.summable_term hw hw').tsum_mul_left]
  exact tsum_congr (fun p ↦ by unfold term law; ring)

/-- The `p`-factor using the full baseline at exponent zero. -/
def localFactor (r : ℝ) (a : ℕ → ℝ) : ℝ :=
  a 0 + ∑' h : ℕ, (r^(h+1) - r^h) * a (h+1)

theorem LocalLaw.local_term (hA : LocalLaw A) (hw : 0 ≤ w) (hw' : w < 1)
    {p : ℕ} (hp : p.Prime) :
    A p 0 * (∑' h, coefficient w A (p^h)) = localFactor ((p:ℝ)^w) (A p) := by
  have h : Summable (fun k : ℕ ↦ coefficient w A (p^k)) :=
    (hA.coefficient_sum hw hw').summable.comp_injective (Nat.pow_right_injective hp.one_lt)
  rw [h.tsum_eq_zero_add, pow_zero, coefficient_one, mul_add, mul_one, localFactor,
    ← ((summable_nat_add_iff 1).mpr h).tsum_mul_left]
  congr 1
  refine tsum_congr (fun k ↦ ?_)
  rw [coefficient, hA.prime_power hp, jordan_prime_succ w hp]
  have hn := (hA.positive p hp).ne'
  field_simp

/-- The Euler product of the main term. -/
theorem LocalLaw.euler (hA : LocalLaw A) (hw : 0 ≤ w) (hw' : w < 1) (hB : 0 < B)
    (hb : HasProd (fun p : Nat.Primes ↦ A p 0) B) :
    HasProd (fun p : Nat.Primes ↦ localFactor (((p:ℕ):ℝ)^w) (A p))
      (series w (law A B)) := by
  have hs := hA.coefficient_sum hw hw'
  have hprod := EulerProduct.eulerProduct_hasProd (coefficient_one w A)
    (fun {_ _} hc ↦ coefficient_mul hc) hs.summable.norm
    (show coefficient w A 0 = 0 by simp [coefficient])
  rw [hA.series_base hw hw' hB, ← hs.tsum_eq]
  exact (hb.mul hprod).congr_fun (fun p ↦ (hA.local_term hw hw' p.property).symm)

theorem localFactor_ge {r : ℝ} {a : ℕ → ℝ} (hr : 1 ≤ r) (ha : ∀ h, 0 ≤ a h) :
    a 0 ≤ localFactor r a := by
  refine le_add_of_nonneg_right (tsum_nonneg (fun h ↦ mul_nonneg ?_ (ha _)))
  exact sub_nonneg.mpr (pow_le_pow_right₀ hr (Nat.le_succ _))

theorem LocalLaw.series_pos (hA : LocalLaw A)
    (hw : 0 ≤ w) (hw' : w < 1) (hB : 0 < B)
    (hb : HasProd (fun p : Nat.Primes ↦ A p 0) B) :
    0 < series w (law A B) := by
  refine hB.trans_le (le_of_tendsto_of_tendsto' hb (hA.euler hw hw' hB hb) (fun s ↦ ?_))
  exact Finset.prod_le_prod₀ (fun (p : Nat.Primes) _ ↦ (hA.positive p p.property).le) (fun p _ ↦
    localFactor_ge (Real.one_le_rpow (by exact_mod_cast p.property.one_lt.le) hw)
      (hA.nonneg p p.property))

theorem good_factor {r b z : ℝ} {a : ℕ → ℝ} (hb : 0 < b)
    (hr : 0 ≤ r) (hr' : r < b)
    (h : ∀ i : ℕ, a (i+1) = z / b^(i+1)) :
    localFactor r a = a 0 + z * (r - 1) / (b - r) := by
  have hg : r / b < 1 := (div_lt_one hb).mpr hr'
  have hg' : 0 ≤ r / b := div_nonneg hr hb.le
  have he : ∀ i : ℕ, (r^(i+1) - r^i) * a (i+1) =
      z * (r - 1) / b * (r/b)^i := by
    intro i
    rw [h, div_pow, pow_succ, pow_succ]
    field_simp
  unfold localFactor
  simp only [he]
  rw [(summable_geometric_of_lt_one hg' hg).tsum_mul_left,
    tsum_geometric_of_lt_one hg' hg]
  have h1 := sub_pos.mpr hg
  have h2 := sub_pos.mpr hr'
  field_simp

/-- The local discrepancy introduced by using baseline 1 in the binary case. -/
theorem baseline_shift (p r : ℝ) (a : ℕ → ℝ) (ha : a 0 = 1 - p⁻¹^2) :
    1 + (∑' h : ℕ, (r^(h+1) - r^h) * a (h+1)) = localFactor r a + p⁻¹^2 := by
  rw [localFactor, ha]
  ring

theorem shifted_factor {r : ℝ} (a : ℕ → ℝ)
    (h : Summable (fun k : ℕ ↦ (r^(k+1) - r^k) * a (k+1))) :
    localFactor r (fun k ↦ a (k-1)) = r * localFactor r a := by
  have ht : ∀ k : ℕ, (r^(k+1+1) - r^(k+1)) * a (k+1) =
      r * ((r^(k+1)-r^k) * a (k+1)) := by
    intro k
    rw [pow_succ, pow_succ]
    ring
  have hs : Summable (fun k : ℕ ↦ (r^(k+1) - r^k) * a k) := by
    apply (summable_nat_add_iff 1).mp
    simp_rw [ht]
    exact h.mul_left r
  unfold localFactor
  simp only [Nat.zero_sub, Nat.add_sub_cancel]
  rw [hs.tsum_eq_zero_add]
  simp_rw [ht, h.tsum_mul_left]
  ring

end BeyondBox.GranvilleCount
