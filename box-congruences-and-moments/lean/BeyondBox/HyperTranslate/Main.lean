module

public import BeyondBox.HyperTranslate.Table
public import BeyondBox.HyperTranslate.Persistence
public import BeyondBox.HyperTranslate.SignedEffects
public import BeyondBox.HyperTranslate.RowScale
public import BeyondBox.HyperCompletion.Main

/-!
# Translation moments for the averaged hyperbola
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion

theorem point_of_weil (hw : WeilEstermann) : PointBound :=
  fun _ _ hQ a _ hk n => C_bound hw hQ a hk n

/-- General and prime variances with the classical complete Kloosterman bound. -/
theorem variance_weil (hw : WeilEstermann) :
    ∃ L, Subpower L ∧ ∀ q : ℕ, 1 < q → ∀ a : ℤ, IsCoprime a (q:ℤ) →
    ∀ H K : ℕ, 0 < H → H ≤ q → 0 < K → K ≤ q →
      second a q H K / (q:ℝ)^2 ≤ L q *
        ((H:ℝ)^2/(q*K) + (H:ℝ)^(10/3:ℝ)/q^2 + (H:ℝ)^4/(q^2*K^2)) ∧
      (Nat.Prime q → K < q → second a q H K / (q:ℝ)^2 ≤ L q *
        ((H:ℝ)^2/(q*K) + (H:ℝ)^4/((q:ℝ)^2*√q))) := by
  obtain ⟨L,hl,h⟩ := short_weil hw
  refine ⟨_,varLoss_subpower hl,?_⟩
  intro q hq a ha H K hh hH hk hK
  exact ⟨unconditional_variance hl h (point_of_weil hw) hq ha hh hk hK,
    fun hp hkp => prime_variance hl h hp ha hH hk hkp⟩

/-- Translation variance under the modular hyperbola box hypothesis. -/
theorem variance_boxes (bh : BH) :
    ∃ L, Subpower L ∧ ∀ q : ℕ, 1 < q → ∀ a : ℤ, IsCoprime a (q:ℤ) →
    ∀ H K : ℕ, 0 < K → K ≤ q →
      second a q H K / (q:ℝ)^2 ≤ L q *
        ((H:ℝ)^2/(q*K) + (H:ℝ)^3/q^2 + (H:ℝ)^4/(q^2*K^2)) := by
  obtain ⟨L,hl,h⟩ := short_BH bh
  exact ⟨_,varLoss_subpower hl,fun _ hq _ ha H _ hk hK =>
    conditional_variance hl h hq ha H hk hK⟩

variable {q H K : ℕ → ℕ} {a : ℕ → ℤ}

theorem Standard.weil (s : Standard q H K a) (hw : WeilEstermann) :
    VarianceExponent q H K a (4/33) ∧
    ((∀ᶠ n in atTop, Nat.Prime (q n)) → VarianceExponent q H K a (1/22)) := by
  obtain ⟨L,hl,h⟩ := short_weil hw
  exact ⟨composite_column s hl h (point_of_weil hw), fun hp => prime_column s hp hl h⟩

theorem Standard.boxes (s : Standard q H K a) (bh : BH) :
    VarianceExponent q H K a (-3/110) ∧
    (∀ ε : ℝ, 0 < ε →
      AtMost q (fun n => badFraction (a n) (q n) (H n) (K n) ε) (-63/110)) := by
  obtain ⟨L,hl,h⟩ := short_BH bh
  exact ⟨conditional_column s hl h, fun _ he => bad_exponent s hl h he⟩

end BeyondBox.HyperTranslate
