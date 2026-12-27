module

public import BeyondBox.ArithmeticChart.Reciprocal

/-!
# Bilinear reciprocal saving with an arbitrary small power loss
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Bilinear BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {p r s : ℕ} [Fact p.Prime]
  {D : Fin r → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {D' : Fin s → Type*} [∀ i, Fintype (D' i)] [∀ i, DecidableEq (D' i)]
  {pairs : Datum → Prop} {C : Fin r → ℝ} {C' : Fin s → ℝ} {K K' ε : ℝ}

theorem growth_power {δ : ℝ} {N : ℕ} (hr : 1 ≤ (r:ℝ) * δ) (hn : (p : ℝ)^δ ≤ N) :
    p ≤ N^r := by
  have h₁ : (1:ℝ) ≤ p := Nat.one_le_cast.mpr (NeZero.pos p)
  have hu : (p:ℝ) ≤ (N:ℝ)^r := by
    calc
      _ = (p:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (p:ℝ)^((r:ℝ)*δ) := Real.rpow_le_rpow_of_exponent_le h₁ hr
      _ = ((p:ℝ)^δ)^r := by rw [mul_comm (r:ℝ),Real.rpow_mul (by positivity),Real.rpow_natCast]
      _ ≤ (N:ℝ)^r := pow_le_pow_left₀ (by positivity) hn _
  exact_mod_cast hu

theorem saving_factor {N H P A B X Y : ℝ}
    (hn : 0 ≤ N) (hh : 0 ≤ H) (hn' : N ≤ P) (hh' : H ≤ P)
    (hp : 0 < P) (ha : 0 < A) (he : 0 < ε)
    (hb : 0 ≤ B) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    let u := ε * A / 2
    (X * (B * N^u) * (Y * H^u) / P)^(A⁻¹) ≤
      (X * B * Y)^(A⁻¹) * P^(ε-A⁻¹) := by
  intro u
  have hu : 0 ≤ u := by unfold u; positivity
  calc
    _ ≤ (X * (B * P^u) * (Y * P^u) / P)^(A⁻¹) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hn hn' hu) hb) hx)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh hh' hu) hy)
        (by positivity) (by positivity)) hp.le
    _ = ((X * B * Y) * (P^u * P^u / P))^(A⁻¹) := by ring_nf
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_add hp,
        ← Real.rpow_sub_one hp.ne',← Real.rpow_mul hp.le]
      rw [show (u + u - 1)*A⁻¹ = ε-A⁻¹ by unfold u;field_simp;ring]

theorem inverse_lifts (S T : Finset (ZMod p)) (c : ZMod p) (w v : ZMod p → ℂ) :
    inverseSum (lifts S) (lifts T) c (pull w) (pull v) =
      ∑ y ∈ T, v y * ∑ x ∈ S, w x * ZMod.stdAddChar (x⁻¹ * (c * y⁻¹)) := by
  rw [inverseSum,bilinear,wave_lifts,lifts,sum_image]
  · simp only [pull,reciprocal,wave,cast_lift,one_mul]
  · exact fun _ _ _ _ h => ZMod.val_injective p (Int.ofNat_inj.mp h)

theorem bilinear_estimate (hr : 0 < r) (hs : 0 < s) (hV : Truncated pairs)
    (hm : (single (rect_window (Fin r))).Realizations pairs D (Fintype.card (Fin r) + 1))
    (hm' : (single (rect_window (Fin s))).Realizations pairs D' (Fintype.card (Fin s) + 1))
    (hc : ∀ i, 0 ≤ C i) (hc' : ∀ i, 0 ≤ C' i)
    (h : ProgressionCover D (Singles (Fin r)) C K)
    (h' : ProgressionCover D' (Singles (Fin s)) C' K') (he : 0 < ε) :
    ∃ B : ℝ, ∀ (p : ℕ) [Fact p.Prime] (S T : Finset (ZMod p)),
      S.Nonempty → T.Nonempty → 0 ∉ S → 0 ∉ T →
      smallDoubling S K → smallDoubling T K' → p ≤ S.card^r → p ≤ T.card^s →
      ∀ c : ZMod p, c ≠ 0 → ∀ w v : ZMod p → ℂ,
      ‖∑ y ∈ T, v y * ∑ x ∈ S, w x * ZMod.stdAddChar (x⁻¹ * (c * y⁻¹))‖ ≤
        (Real.sqrt ((S.card:ℝ) * T.card) * twoNorm S w * twoNorm T v) *
          (B * (p:ℝ)^(ε-((r*s*2 : ℕ) : ℝ)⁻¹)) := by
  let A : ℝ := ((r*s*2 : ℕ) : ℝ)
  have ha : 0 < A := by unfold A; positivity
  let u := ε*A/2
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨k,B,hB,h₁⟩ := reciprocal_input hr hV hm hc h hu
  obtain ⟨l,L,hL,h₂⟩ := reciprocal_input hs hV hm' hc' h' hu
  refine ⟨(colourCost r * B * (colourCost s * L))^(A⁻¹),?_⟩
  intro p hp S T hn hn' hx hy hd hd' hS hT c hne w v
  have hs₁ := h₁ p (lifts S) (hn.image _) (lifts_inj S) (pulls_units hx)
    (by rw [residue_lifts]; exact hd)
  have hs₂ := h₂ p (lifts T) (hn'.image _) (lifts_inj T) (pulls_units hy)
    (by rw [residue_lifts]; exact hd')
  have hq := bilinear_saving hs₁ hs₂ hr hs (by rwa [card_lifts]) (by rwa [card_lifts])
    c (isUnit_iff_ne_zero.mpr hne) (pull w) (pull v)
  rw [inverse_lifts,BoxMoments.Bilinear.denominator,card_lifts,card_lifts,twoNorm,twoNorm,mass_lifts,mass_lifts] at hq
  refine hq.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hS' : (S.card:ℝ) ≤ p := by exact_mod_cast (card_le_univ S).trans_eq (ZMod.card p)
  have hT' : (T.card:ℝ) ≤ p := by exact_mod_cast (card_le_univ T).trans_eq (ZMod.card p)
  rw [← mul_assoc (colourCost s) L]
  exact saving_factor (Nat.cast_nonneg _) (Nat.cast_nonneg _) hS' hT' hp' ha he
    (zero_le_one.trans hB) (colourCost_nonneg r) (mul_nonneg (colourCost_nonneg s) (zero_le_one.trans hL))

end BeyondBox.ArithmeticChart
