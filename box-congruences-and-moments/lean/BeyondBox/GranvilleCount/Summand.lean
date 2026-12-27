module

public import BeyondBox.GranvilleCount.Sigma

/-!
# The individual term bound with its full exponent
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

variable {A : ℕ → ℕ → ℝ} {B : ℝ}

theorem LocalLaw.sigma_le (hA : LocalLaw A) (hB : 0 < B)
    (hb : HasProd (fun p : Nat.Primes ↦ A p 0) B)
    {m : ℕ} (hm : 0 < m) : sigma (law A B) m ≤ law A B m 1 := by
  rw [show law A B m 1 = B * normalized A m by rw [law,mul_one]]
  exact le_of_tendsto_of_tendsto' (hA.sigma_product hB hb hm)
    (normalized_product hA.positive hb hm.ne') fun s ↦
      Finset.prod_le_prod₀ (fun p _ ↦ sub_nonneg.mpr (hA.anti _ p.property (Nat.le_succ _)))
        (fun p _ ↦ sub_le_self _ (hA.nonneg _ p.property _))

theorem LocalLaw.summand_bound (hA : LocalLaw A) (hB : 0 < B)
    (hb : HasProd (fun p : Nat.Primes ↦ A p 0) B)
    (w : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      |(m:ℝ)^w * sigma (law A B) m| ≤ C * (m:ℝ)^(w-2+ε) := by
  obtain ⟨C,hC,h⟩ := (hA.density hB).decay ε he
  refine ⟨C,hC,fun m hm ↦ ?_⟩
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd := h m 1 (by simpa only [mul_one])
  rw [mul_one] at hd
  rw [abs_of_nonneg (mul_nonneg (by positivity) (hA.sigma_nonneg hB hb hm)),
    show w-2+ε = w+(-2+ε) by ring, Real.rpow_add hm', mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ((hA.sigma_le hB hb hm).trans hd) (by positivity)

end BeyondBox.GranvilleCount
