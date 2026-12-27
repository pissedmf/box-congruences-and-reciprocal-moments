module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.PSeries
public import BoxMoments.Pairing.Orient

/-!
# Exact and truncated square-part inversion
-/

@[expose] public section

noncomputable section

open Finset Real ArithmeticFunction
open scoped Classical

namespace BeyondBox.TwistParameters

/-- Möbius coefficients viewed in the real numbers. -/
def mob (d : ℕ) : ℝ := moebius d

lemma mob_abs (d : ℕ) : |mob d| ≤ 1 := by
  unfold mob
  exact_mod_cast abs_moebius_le_one (n := d)

lemma mob_sum (t : ℕ) :
    ∑ d ∈ t.divisors, mob d = if t = 1 then 1 else 0 := by
  have h : ∑ d ∈ t.divisors, moebius d = if t = 1 then 1 else 0 := by
    rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius, ArithmeticFunction.one_apply]
  unfold mob
  exact_mod_cast h

/-- The two independent truncations on square part and Möbius variable. -/
def cuts (L : ℝ) : Finset (ℕ × ℕ) := Icc 1 ⌊L⌋₊ ×ˢ Icc 1 ⌊L⌋₊

lemma cuts_card {L : ℝ} (hL : 0 ≤ L) : ((cuts L).card : ℝ) ≤ L^2 := by
  rw [cuts, card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, sq]
  exact mul_self_le_mul_self (by positivity) (Nat.floor_le hL)

def kernel (L : ℝ) (t : ℕ) (f : ℕ → ℝ) :=
  ∑ e ∈ cuts L, if e.1 * e.2 ∣ t then mob e.2 * f e.1 else 0

lemma divisor_pair {t : ℕ} (ht : 0 < t) {e : ℕ × ℕ} (he : e.1 * e.2 ∣ t) :
    e ∈ t.divisors ×ˢ t.divisors :=
  mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right _ _) he, ht.ne'⟩,
    Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) he, ht.ne'⟩⟩

lemma kernel_bound {L B : ℝ} {t : ℕ} (ht : 0 < t) (hB : 0 ≤ B)
    {f : ℕ → ℝ} (hf : ∀ s ∈ t.divisors, |f s| ≤ B) :
    |kernel L t f| ≤ (t.divisors.card : ℝ)^2 * B := by
  let U := (cuts L).filter (fun e => e.1 * e.2 ∣ t)
  have hu : U ⊆ t.divisors ×ˢ t.divisors :=
    fun _ he => divisor_pair ht (mem_filter.mp he).2
  unfold kernel
  rw [← sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul U _ B (fun e he => ?_)).trans ?_
  · rw [abs_mul]
    simpa using mul_le_mul (mob_abs e.2) (hf _ (mem_product.mp (hu he)).1)
      (abs_nonneg _) zero_le_one
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hB
    have h := card_le_card hu
    rw [card_product, ← sq] at h
    exact_mod_cast h

/-- Inversion holds for arbitrary tests. In particular no monotonicity in the
candidate square part is needed, even for simultaneous height conditions. -/
lemma kernel_exact {L : ℝ} {t : ℕ} (ht : 0 < t) (htL : (t : ℝ) ≤ L) (f : ℕ → ℝ) :
    kernel L t f = f t := by
  have hsub : t.divisors ⊆ Icc 1 ⌊L⌋₊ := fun a ha =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha, (Nat.le_of_dvd ht
      (Nat.mem_divisors.mp ha).1).trans (Nat.le_floor htL)⟩
  unfold kernel
  rw [← sum_subset (s₁ := t.divisors ×ˢ t.divisors) (s₂ := cuts L)
    (product_subset_product hsub hsub) (fun e _ he => ite_eq_right
      (fun hd => he (divisor_pair ht hd))), sum_product]
  have hi (s : ℕ) (hs : s ∈ t.divisors) :
      (∑ k ∈ t.divisors, if s*k ∣ t then mob k * f s else 0) =
        if s = t then f s else 0 := by
    have hd := (Nat.mem_divisors.mp hs).1
    have hp := Nat.div_pos (Nat.le_of_dvd ht hd) (Nat.pos_of_mem_divisors hs)
    have heq : t.divisors.filter (fun k => s*k ∣ t) = (t/s).divisors := by
      ext k
      rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_div_iff_mul_dvd hd]
      exact ⟨fun h => ⟨h.2, hp.ne'⟩, fun h =>
        ⟨⟨dvd_trans (dvd_mul_left _ _) h.1, ht.ne'⟩, h.1⟩⟩
    rw [← sum_filter, heq, ← sum_mul, mob_sum]
    by_cases h : s = t
    · subst s
      simp [Nat.div_self ht]
    · simp [h, show t/s ≠ 1 from fun hh => h (Nat.eq_of_dvd_of_div_eq_one hd hh)]
  rw [sum_congr rfl hi]
  simp [Nat.mem_divisors, ht.ne']

end BeyondBox.TwistParameters
