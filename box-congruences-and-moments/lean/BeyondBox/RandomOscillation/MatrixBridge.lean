module

public import BeyondBox.RandomOscillation.Words
public import BeyondBox.RandomOscillation.Pointwise
public import BeyondBox.RandomOscillation.Scale
public import BeyondBox.DigitMatrix.Profile

/-!
# Converting the two digit estimates to the exceptional-set cover
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Module BeyondBox.ProductDensity BeyondBox.DigitMatrix
open scoped Classical

namespace BeyondBox.RandomOscillation

variable {D : Type*} [Fintype D] {m n J : ℕ} {p h b ρ C Δ χ : ℝ}

/-- An input concerning only a deterministic nested sequence of spaces and
a finite row law. Discharged by the digit matrix rank lemma. -/
def RankInput (v : D ↪ ℝ) (C h : ℝ) (m n : ℕ) : Prop :=
  ∀ (dif : Bool) (wp : (Fin n → D) → ℝ),
    (∀ w, 0 ≤ wp w) → 0 ≤ C → PrefixBound wp C h →
    ∀ (H : Fin n → Submodule ℝ (Fin m → ℝ)), Monotone H → ∀ E : Finset (Fin n),
    (∑ w : Fin m → Fin n → D with ∀ k ∉ E, V v dif w k ∈ H k, ∏ i, wp (w i)) ≤
      C ^ m * (Fintype.card D : ℝ) ^ (m * E.card) *
        exp (-h * ((∑ k, (m - finrank ℝ (H k)) : ℕ) : ℝ))

/-- Uniform small-ball input at one row count and one prefix length. -/
def AntiInput (v : D ↪ ℝ) (C h b ρ Δ : ℝ) (m n : ℕ) : Prop :=
  ∀ (wp : (Fin n → D) → ℝ) (dif : Bool) (ξ : Fin m → ℝ) (E : Finset (Fin n)) (R : ℝ),
    (∀ w, 0 ≤ wp w) → (∑ w, wp w) = 1 → PrefixBound wp C h →
    0 < R → (∀ i, R ≤ |ξ i|) → (E.card : ℝ) ≤ ρ * n →
    (∑ w : Fin m → Fin n → D with ∀ k ∉ E, |V v dif w k ⬝ᵥ ξ| ≤ Δ * R / 4,
      ∏ i, wp (w i)) ≤ exp (-b * n * log m)

/-- Repeat each block space at all the positions of its block. -/
def repeatSpace (l : ℕ) (H : Fin J → Submodule ℝ (Fin m → ℝ)) (k : Fin (J * (l+1))) :=
  H (finProdFinEquiv.symm k).1

lemma monotone_repeatSpace (l : ℕ) {H : Fin J → Submodule ℝ (Fin m → ℝ)}
    (hH : Monotone H) : Monotone (repeatSpace l H) := by
  intro k k' hkk
  apply hH
  exact Nat.div_le_div_right hkk

def totalCodim (l : ℕ) (H : Fin J → Submodule ℝ (Fin m → ℝ)) : ℕ :=
  ∑ k, (m - finrank ℝ (repeatSpace l H k))

lemma totalCodim_eq (l : ℕ) (H : Fin J → Submodule ℝ (Fin m → ℝ)) :
    totalCodim l H = (l+1) * ∑ j, (m - finrank ℝ (H j)) := by
  unfold totalCodim
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin J × Fin (l+1) ≃ Fin (J*(l+1)))]
  have he (j : Fin J) (i : Fin (l+1)) : repeatSpace l H (finProdFinEquiv (j,i)) = H j := by
    rw [repeatSpace, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ _i : Fin (l+1), (m - finrank ℝ (H j)) := by
      exact sum_congr rfl fun i _ =>
        congrArg (fun S : Submodule ℝ (Fin m → ℝ) => m - finrank ℝ S) (he j i)
    _ = _ := by simp

lemma totalCodim_le (l : ℕ) (H : Fin J → Submodule ℝ (Fin m → ℝ)) :
    totalCodim l H ≤ m * (J * (l+1)) := by
  have h : totalCodim l H ≤ ∑ _k : Fin (J*(l+1)), m :=
    sum_le_sum fun _ _ => Nat.sub_le _ _
  simpa [mul_comm] using h

namespace Rates

variable [MeasurableSpace D] [MeasurableSingletonClass D]
  {ν : Measure (ℕ → D)} [IsProbabilityMeasure ν]
  (r : Rates m p h b ρ (Fintype.card D) Δ χ) {v : D ↪ ℝ}

theorem digit_estimates {R : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C) (hp : Prefix ν C h)
    (dif : Bool) (ξ : Fin m → ℝ) (hξ : ∀ i, ξ i ∈ freq R)
    (hrank : RankInput v C h m (r.blocks R * (r.l+1)))
    (hanti : AntiInput v C h b ρ Δ m (r.blocks R * (r.l+1))) :
    r.ColumnBounds (rows ν m)
      (fun w k => scalar v dif w ξ k.val) (r.cutoff (J := r.blocks R)) C
      (totalCodim r.l (profile (J := r.blocks R) (dictionary m v) r.B ξ)) := by
  let J := r.blocks R
  let n := J * (r.l+1)
  let H := profile (J := J) (dictionary m v) r.B ξ
  have hH : Monotone H := profile_monotone _ r.B_pos.le _
  have hwp := wp_prefix hp n
  constructor
  · exact Nat.cast_nonneg _
  · rw [← r.N_natCast]
    exact_mod_cast totalCodim_le r.l H
  · intro s _
    have h := hrank dif (wp ν n) wp_nonneg (zero_le_one.trans hC) hwp
      (repeatSpace r.l H) (monotone_repeatSpace _ hH) (omissions r.l s)
    refine le_trans (rows_le_sum _ ?_) h
    intro w hw
    change Survives s (fun k : Fin (r.blocks R * (r.l+1)) => scalar v dif w ξ k.val)
      r.cutoff at hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro k hk
    apply V_mem_profile
    rw [← scalar_eq_dot]
    exact Survives.column hw hk
  · intro s hs
    have hE : ((omissions r.l s).card : ℝ) ≤ ρ * n := by
      have hh := omissions_card_real hs r.overhead
      have hρ := mul_le_mul_of_nonneg_right r.ρ_budget (r.N_nonneg J)
      exact (hh.trans hρ).trans_eq (congrArg (ρ * ·) (r.N_natCast J).symm)
    rw [← r.N_natCast]
    have h := hanti (wp ν n) dif ξ (omissions r.l s) R wp_nonneg (sum_wp_one ν n) hwp
      (zero_lt_one.trans_le hR) (fun i => (hξ i).1) hE
    refine le_trans (rows_le_sum _ ?_) h
    intro w hw
    change Survives s (fun k : Fin (r.blocks R * (r.l+1)) => scalar v dif w ξ k.val)
      r.cutoff at hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro k hk
    rw [← scalar_eq_dot]
    exact (Survives.column hw hk).trans (r.cutoff_bound hR _)

end Rates

end BeyondBox.RandomOscillation
