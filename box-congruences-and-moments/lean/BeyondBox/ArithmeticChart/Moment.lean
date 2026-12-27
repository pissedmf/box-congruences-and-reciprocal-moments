module

public import BeyondBox.ArithmeticChart.Scalar
public import BeyondBox.Bilinear

/-!
# Weighted reciprocal moments from bounded doubling
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {r : ℕ}
  {D : Fin r → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {pairs : Datum → Prop} {C : Fin r → ℝ} {K ε : ℝ}

/-- This also supplies the two independent inputs used by
`BeyondBox.bilinear_saving` for possibly different moment orders. -/
theorem reciprocal_input (hr : 0 < r) (hV : Truncated pairs)
    (hm : (single (rect_window (Fin r))).Realizations pairs D (Fintype.card (Fin r) + 1))
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles (Fin r)) C K) (he : 0 < ε) :
    ∃ (k : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset ℤ),
      S.Nonempty → Set.InjOn (fun x : ℤ => (x : ZMod p)) S →
      (∀ x ∈ S, IsUnit (x : ZMod p)) → smallDoubling (residueSet p S) K →
      Input p r k S (B * (S.card : ℝ)^ε) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨k,B,hB,h'⟩ := multilinear hV hm hc h (div_pos he hr')
  refine ⟨k,B,hB,?_⟩
  intro p hp S hn hi hu hs
  have h₁ := h' p (fun _ => S) (fun _ => hn) (fun _ => hi) (fun _ => hs)
  have h₂ : ((box fun _ : Fin r => S).card : ℝ) = (S.card : ℝ)^r := by simp [card_box]
  rw [h₂,← Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ hr'.ne'] at h₁
  have h₃ : (1 : ℝ) ≤ S.card := Nat.one_le_cast.mpr hn.card_pos
  exact ⟨hu,hi,fun _ => h₁,one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow h₃ he.le)⟩

theorem moment_estimate (hr : 0 < r) (hV : Truncated pairs)
    (hm : (single (rect_window (Fin r))).Realizations pairs D (Fintype.card (Fin r) + 1))
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles (Fin r)) C K) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset ℤ),
      S.Nonempty → Set.InjOn (fun x : ℤ => (x : ZMod p)) S →
      (∀ x ∈ S, IsUnit (x : ZMod p)) → smallDoubling (residueSet p S) K →
      ∀ c : ZMod p, IsUnit c → ∀ w : ℤ → ℂ,
      evenMoment r (wave S (reciprocal c) w) ≤
        B * (S.card : ℝ)^ε * Repeated.cost p S.card r * mass S w ^ r := by
  obtain ⟨k,B,hB,h'⟩ := reciprocal_input hr hV hm hc h he
  refine ⟨colourCost r * B,mul_nonneg (colourCost_nonneg r) (zero_le_one.trans hB),?_⟩
  intro p hp S hn hi hu hs c hu' w
  have ht := h' p S hn hi hu hs
  rw [mul_assoc (colourCost r) B]
  exact reciprocal_moment hr ht.units ht.inj ht.comparison ht.one_le c hu' w

end BeyondBox.ArithmeticChart
