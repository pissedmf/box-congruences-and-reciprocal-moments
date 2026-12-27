module

public import BeyondBox.ArithmeticChart.Moment

/-!
# Removing the normalization and returning to the original residue weights
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {r p : ℕ} [Fact p.Prime]
  {D : Fin r → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {pairs : Datum → Prop} {C : Fin r → ℝ} {K ε : ℝ}

def pull (w : ZMod p → ℂ) (x : ℤ) := w (x : ZMod p)

theorem pulls_units {S : Finset (ZMod p)} (hu : 0 ∉ S) :
    ∀ x ∈ lifts S, IsUnit (x : ZMod p) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [cast_lift,isUnit_iff_ne_zero]
  exact fun h => hu (h ▸ hy)

theorem mass_lifts (S : Finset (ZMod p)) (w : ZMod p → ℂ) :
    mass (lifts S) (pull w) = mass S w := by
  rw [mass,mass,lifts,sum_image]
  · simp only [pull,cast_lift]
  · exact fun _ _ _ _ h => ZMod.val_injective p (Int.ofNat_inj.mp h)

theorem wave_lifts (S : Finset (ZMod p)) (w : ZMod p → ℂ) (c : ZMod p) :
    wave (lifts S) (reciprocal c) (pull w) = wave S (fun x => c * x⁻¹) w := by
  funext u
  rw [wave,wave,lifts,sum_image]
  · simp only [pull,reciprocal,cast_lift]
  · exact fun _ _ _ _ h => ZMod.val_injective p (Int.ofNat_inj.mp h)

theorem weight_cost (S : Finset (ZMod p)) (r : ℕ) :
    Repeated.cost p S.card r * (p:ℝ) ≤ p + (S.card : ℝ)^r := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  rw [Repeated.cost,max_mul_of_nonneg _ _ hp.le,one_mul,div_mul_cancel₀ _ hp.ne']
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hp.le)

theorem reciprocal_estimate (hr : 0 < r) (hV : Truncated pairs)
    (hm : (single (rect_window (Fin r))).Realizations pairs D (Fintype.card (Fin r) + 1))
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles (Fin r)) C K) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)),
      S.Nonempty → 0 ∉ S → smallDoubling S K → ∀ w : ZMod p → ℂ,
      (∑ u : ZMod p, ‖∑ x ∈ S, w x * ZMod.stdAddChar (x⁻¹ * u)‖ ^ (2*r)) ≤
        B * (S.card : ℝ)^ε * (p + (S.card : ℝ)^r) * mass S w ^ r := by
  obtain ⟨B,hB,h'⟩ := moment_estimate hr hV hm hc h he
  refine ⟨B,hB,?_⟩
  intro p hp S hn hu hs w
  have hq := h' p (lifts S) (hn.image _) (lifts_inj S) (pulls_units hu)
    (by rw [residue_lifts]; exact hs) 1 isUnit_one (pull w)
  rw [wave_lifts,mass_lifts,card_lifts,evenMoment] at hq
  simp only [wave,one_mul] at hq
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  refine ((div_le_iff₀ hp').mp hq).trans ?_
  rw [mul_right_comm _ (mass S w ^ r),mul_assoc (B * (S.card:ℝ)^ε)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weight_cost S r) (by positivity))
    (pow_nonneg (mass_nonneg _ _) _)

end BeyondBox.ArithmeticChart
