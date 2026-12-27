module

public import BeyondBox.TupleBudgets.Price
public import BeyondBox.TupleBudgets.Cut

/-!
# The prime-sieve and weight costs grow only as a log cube
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

variable {ι : Type*} [Fintype ι] {P : ProductInput} {s : ℤ} {L : ℝ}

omit [Fintype ι] in
theorem Cut.saved (g : Cut P s L) (D : Box ι)
    (hx : D.large.extra = logPrimes (primeLimit L)) :
    2 * L * D.saving (cut L) ≤ 24 * (log L)^3 := by
  have ht := g.finish.trans g.below
  have hp : 0 < L := by linarith [g.large]
  have hz : 0 < log L := by linarith [g.logLarge]
  have hh : D.large.extra.filter (· ≤ cut L) = logPrimes (log (cut L)) := by
    rw [hx,← ProductInput.initial_eq (Cut.cut_pos L)]
    ext p
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₂),(logPrimes_mem.mp h₁).1⟩
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      have he := Nat.le_of_lt_succ (mem_range.mp h₁)
      refine mem_filter.mpr ⟨?_,he⟩
      exact logPrimes_mem.mpr ⟨h₂,(log_le_log (by exact_mod_cast h₂.pos : (0:ℝ)<p)
        (by exact_mod_cast he)).trans ht⟩
  obtain ⟨h₀,hr,hm,_⟩ := P.since g.start
  have h₁ := zero_lt_one.trans_le h₀
  have h₂ := (P.since (g.start.trans ht)).2.1
  have he := D.saving_bound (cut L) P.positive h₁ (h₁.trans_le ht) hr h₂
    (by rw [hh]; exact hm _ le_rfl) (by rw [hx]; exact hm _ ht)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*L)).trans ?_
  rw [primeLimit,div_div_eq_mul_div]
  field_simp
  linarith [g.finish]

def priceConstant (P : ProductInput) (K n : ℕ) : ℝ :=
  (coefficient K + 3)^n * (24 * coefficient K + 2 + 8 / P.C * (coefficient K + 3))

theorem Cut.price_bound (g : Cut P s L) (D : Box ι) (K : ℕ)
    (hx : D.large.extra = logPrimes (primeLimit L)) :
    totalPrice D K (cut L) (2*L) (modelMajorant P L) L⁻¹ ≤
      priceConstant P K (Fintype.card ι) * (log L)^3 := by
  have hC : 0 ≤ coefficient K := by unfold coefficient; positivity
  have hc := P.positive
  have hp : 0 < L := by linarith [g.large]
  have hz : 0 < log L := by linarith [g.logLarge]
  have he : L⁻¹ ≤ 3 := by
    exact (inv_le_one_of_one_le₀ (by linarith [g.large] : 1 ≤ L)).trans (by norm_num)
  have hl : 1 ≤ log L := by linarith [g.logLarge]
  have h₁ : log L ≤ log L^3 := by
    simpa using pow_le_pow_right₀ hl (show 1 ≤ 3 by omega)
  have h₂ : 1 ≤ log L^3 := hl.trans h₁
  have hw : modelMajorant P L * (coefficient K + L⁻¹) ≤
      8 / P.C * log L^3 * (coefficient K + 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) (add_le_add le_rfl he)
      (by positivity) (by positivity)
  rw [totalPrice,priceConstant,mul_assoc ((coefficient K + 3) ^ _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hh := mul_le_mul_of_nonneg_left (g.saved D hx) hC
  have ht := mul_inv_cancel₀ hp.ne'
  linarith

theorem price_eventually (ι : Type*) [Fintype ι] (P : ProductInput) (s : ℤ)
    (K : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ D : Box ι, D.large.extra = logPrimes (primeLimit L) →
      totalPrice D K (cut L) (2*L) (modelMajorant P L) L⁻¹ ≤ L^(η/4) := by
  filter_upwards [cut_eventually P s, absorb_constant (priceConstant P K (Fintype.card ι))
    3 (show 0 < η/4 by positivity)] with L g h
  exact fun D hx => (g.price_bound D K hx).trans h

end BeyondBox.TupleBudgets
