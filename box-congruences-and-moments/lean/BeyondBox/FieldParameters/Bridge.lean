module

public import BeyondBox.FieldParameters.Valuations
public import BeyondBox.FieldParameters.Parameters
public import BeyondBox.BranchFactors.Cutoff

/-!
# The two Vojta cutoffs and excess valuations for a branch cover
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter BranchFactors BoxMoments.Geometry

variable {τ ν ι : Type*} [Fintype ι] {m B : ℕ} {A : Parameters τ ν}
    {R : Reduced τ} {pairs : Datum → Prop}

/-- Full equality of valuations, sharpening the one-sided estimate
sufficient for the height calculation. -/
theorem repeats_factorization {F : ℕ} (hF : 0 < F) (p : ℕ) :
    (repeats F).factorization p = F.factorization p - 1 := by
  refine le_antisymm ?_ (repeat_bound F p)
  unfold repeats
  rw [Nat.factorization_div (show radical F ∣ F from F.prod_primeFactors_dvd), Finsupp.tsub_apply]
  by_cases hp : p.Prime
  · by_cases hd : p ∣ F
    · have hs : p ∣ radical F :=
        dvd_prod_of_mem (fun i : ℕ ↦ i) (Nat.mem_primeFactors.mpr ⟨hp, hd, hF.ne'⟩)
      have he := hp.factorization_pos_of_dvd (radical_pos F).ne' hs
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    omega

theorem branch_accepts (R : Reduced τ) (t : τ) {Z k d : ℕ} (hk : 0 < k)
    (hd : ArithmeticFunction.moebius d ≠ 0) :
    accepts Z (repeats (R.F t)) k d ↔ (Z*k).Coprime d ∧
      (∀ p : ℕ, p.Prime → p ∣ Z*k → (R.F t).factorization p - 1 = k.factorization p) ∧
      d^2 ∣ R.F t :=
  accepts_valuation (R.nonzero t) (repeats_pos (R.nonzero t)) hk hd
    (repeats_factorization (R.nonzero t))

theorem power_growth (R : Reduced τ) {s : ℝ → Finset τ}
    (hs : ∀ T, 1 ≤ T → ∀ t ∈ s T, R.h t ≤ P T) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ᶠ T : ℝ in atTop, ∀ t ∈ s T, R.K t ≤ T ^ r := by
  refine ⟨1 + (1 + δ) * R.r, le_add_of_nonneg_right (by unfold δ; positivity), ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop R.C] with T h1 hC
  intro t ht
  have hp := zero_lt_one.trans_le h1
  rw [Real.rpow_add hp, Real.rpow_one, Real.rpow_mul_natCast hp.le]
  refine (R.K_le t).trans <| mul_le_mul hC ((R.W_le t).trans ?_) (R.W_pos t).le hp.le
  exact pow_le_pow_left₀ (R.h_pos t).le (hs _ h1 _ ht) _

theorem Cutoff.of_cover (G : Cover R ι m B) (hv : Truncated pairs) (M : Models pairs R)
    (deg : A.degree = (B : ℝ)) (height : ∀ t, A.H t = R.h t)
    (disc : ∀ t, A.disc t = (G.disc t : ℝ)) (excess : ∀ t, (A.K t : ℝ) = R.K t) :
    Cutoff A (2 * (m:ℝ) / B) := by
  constructor
  · apply G.height_discard hv M
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    intro t ht
    obtain ⟨ha, hh⟩ := mem_filter.mp ht
    have he := (A.mem_admissible T hT t).mp ha
    rw [disc, deg, Real.rpow_natCast] at he
    rw [height] at hh
    exact ⟨hh, he⟩
  · apply k_discard hv M
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    intro t ht
    obtain ⟨ha, hk⟩ := mem_filter.mp ht
    have he := (A.mem_short T hT t).mp ha
    rw [height] at he
    have h := (Nat.floor_lt (by positivity : 0 ≤ T ^ α)).mp hk
    rw [excess] at h
    exact ⟨he, h⟩

theorem cover_parameters (G : Cover R ι m B) :
    0 < (B : ℝ) ∧ 0 ≤ 2 * (m:ℝ) / B ∧ 2 * (m:ℝ) / B < 1 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr G.positive
  have hb := (lt_div_iff₀ hm).mp G.hyperbolic
  have hp : 0 < (B:ℝ) := by linarith
  exact ⟨hp, by positivity, (div_lt_one hp).mpr hb⟩

end BeyondBox.FieldParameters
