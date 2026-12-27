module

public import BeyondBox.LocalTitchmarsh.Labelled
public import BeyondBox.LocalTitchmarsh.Sizes

/-!
# Explicit asymptotic exponents with all outer-box parameters quantified
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Filter Real

/-- Every prime not exceeding exp(L^ρ), with no cap on its exponent. -/
def primesThrough (L ρ : ℝ) : Finset ℕ :=
  (range (⌊exp (L ^ ρ)⌋₊ + 1)).filter Nat.Prime

theorem primesThrough_mem {p : ℕ} {L ρ : ℝ} :
    p ∈ primesThrough L ρ ↔ p.Prime ∧ (p:ℝ) ≤ exp (L ^ ρ) := by
  rw [primesThrough, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (exp_pos _).le]
  exact and_comm

variable {ι : Type*} [Fintype ι] [Nonempty ι] {K : ℕ} {s : ℤ}
    {α : ι → ℝ} {ρ η ε : ℝ}

omit [Nonempty ι] in
theorem rate_saving (s : ℤ) (hK : 0 < K)
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hη' : η ≤ 1)
    (hl : ∀ i, ρ + 8 * η ≤ α i) (hu : ∀ i, α i ≤ 1/2)
    (he : 3 * Fintype.card ι * η < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ P : ℝ, 0 ≤ P →
      (15 + 4 * blockConstant (Fintype.card ι) s.natAbs) * (P * primaryRate K α ρ η L) ≤
        c * P * L ^ (-(∑ i, α i) + Fintype.card ι * ρ + ε) := by
  obtain ⟨b, hb, ht⟩ := family_saving s.natAbs hK α hρ hη hη' hl hu he
  refine ⟨2*b, by positivity, ?_⟩
  filter_upwards [ht] with L h
  intro P hp
  have hc := blockConstant_pos (Fintype.card ι) s.natAbs
  have hr : 0 ≤ primaryRate K α ρ η L := (failureRate_mem _ _).1
  have ha := mul_nonneg hp hr
  have hd := mul_nonneg hc.le ha
  linarith only [ha, hd, h P hp]

/-- One implied constant is uniform over the modulus block, real endpoints and finite
record alphabets. The remaining analytic and combinatorial data enter through Input. -/
theorem localized_family (s : ℤ) (hK : 0 < K)
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hη' : η ≤ 1)
    (hl : ∀ i, ρ + 8 * η ≤ α i) (hu : ∀ i, α i ≤ 1/2)
    (he : 3 * Fintype.card ι * η < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Q : ℕ) (I : ι → Segment) (z : ℝ) (β γ : Type) [Fintype β] [Fintype γ],
      Input β γ Q I s (primesThrough L ρ) (primaryRate K α ρ η L) z →
      lawError Q I s (primesThrough L ρ) ≤
        c * (Q * realVolume I) * L ^ (-(∑ i, α i) + Fintype.card ι * ρ + ε) ∧
      ∀ w : (Option ι → ℕ) → ℝ,
        (∑ t : State Q I, |μ s t - w t.val| ≤ Q * realVolume I * primaryRate K α ρ η L) →
        countError Q I s w ≤
          c * (Q * realVolume I) * L ^ (-(∑ i, α i) + Fintype.card ι * ρ + ε) := by
  obtain ⟨c, hc, ht⟩ := rate_saving s hK hρ hη hη' hl hu he
  refine ⟨c, hc, ?_⟩
  filter_upwards [ht] with L h
  intro Q I z β γ _ _ d
  have hd := d.estimates (fun _ => default)
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) hd.volume.le
  refine ⟨d.joint_law.trans ((mul_le_mul_of_nonneg_right ?_ (mul_nonneg hp hd.rate)).trans
    (h _ hp)), fun w hw => (d.weighted w hw).trans (h _ hp)⟩
  linarith

end BeyondBox.LocalTitchmarsh
