module

public import BeyondBox.Contact.Reduction

/-!
# No negative test curve after allowing for marked digits

Choose the characteristic using the strict margin on the fixed curve.
Then choose a field power on that reduction. This order of choices is
essential because the bounded cost can depend on the characteristic.
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments Clustered
open scoped Classical

namespace BeyondBox.Contact

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {Λ : Finset (ι → ℕ)} {K N r : ℕ} {ρ : ℚ} {θ μ : J → ℝ} {b : ι → J}
  {n : J → ℕ} {δ L : ℝ}

theorem characteristic {ε D : ℝ} (he : 0 < ε) :
    ∀ᶠ ℓ : ℕ in atTop, 1 < ℓ ∧ D ≤ ((ℓ:ℝ)-1)*ε := by
  obtain ⟨l,hl⟩ := exists_nat_gt (D/ε + 1)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop l] with ℓ hℓ h
  exact ⟨hℓ,(div_le_iff₀ he).mp (by linarith [show (l:ℝ) ≤ ℓ by exact_mod_cast h])⟩

theorem Spread.curve (H : Spread Λ b θ K N r n δ L μ)
    (P : Parameters Λ b θ K N ρ δ) : 0 ≤ L + cost r n μ := by
  by_contra! hn
  let w := (r:ℝ) * ∑ j, (n j:ℝ)
  obtain ⟨ε,he,hε⟩ := exists_pos_mul_lt (neg_pos.mpr hn) w
  let a := -(L + cost r n μ + w*ε)
  have ha : 0 < a := by unfold a; linarith only [hε]
  obtain ⟨D,_,hD⟩ := H
  obtain ⟨ℓ,⟨u,hu,hs,C,s,hc⟩,hl,hb⟩ :=
    (hD.and_eventually (characteristic (D := D) he)).exists
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hl : 1 < (ℓ:ℝ))
  let E := overhead r (Fintype.card ι) s n C
  obtain ⟨t,⟨B⟩,ht'⟩ := (hc.and_eventually (ht.eventually (eventually_gt_atTop (E/a)))).exists
  have hq := (div_lt_iff₀ ha).mp ht'
  have hall (j) : u j t ≤ (ℓ:ℝ)^t * (μ j + ε) := by
    rw [← hu j]
    exact (le_add_of_nonneg_right he.le).trans (iteration (hs j) t hb)
  have hg := aggregate r n (by positivity) he.le hall
  change cost r n _ ≤ (ℓ:ℝ)^t * (cost r n μ + w*ε) at hg
  have hB : -E ≤ (ℓ:ℝ)^t * L + cost r n (fun j => u j t) := B.bound P
  change E < (ℓ:ℝ)^t * a at hq
  unfold a at hq
  linarith only [hg,hB,hq]

end BeyondBox.Contact
