module

public import BeyondBox.CommonFrequency.Lifts
public import BeyondBox.CommonFrequency.Bias

/-!
# A common envelope for each divisor and every admissible rectangle
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q g H K r z a : ℕ} {D : ℝ} [NeZero q]

def layer (q g z a : ℕ) (x : Choice) (v : ZMod q) : ℝ :=
  (selected q g z x.i x.n x.R a v).card

def predSlope (q g z : ℕ) (x : Choice) : ℝ :=
  (countRows q g z x.i x.n : ℝ) * x.R / q

def layerVar (q : ℕ) [NeZero q] (g z a : ℕ) (x : Choice) : ℝ :=
  variance (layer q g z a x) (predSlope q g z x) x.L

theorem shifted_energy (w : ZMod q → ℝ) (m m' E : ℝ) (L : ℕ)
    (h : |m*L - m'*L| ≤ E) :
    variance w m' L ≤ 2 * variance w m L + 2*E^2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  have h₁ (y : ZMod q) (_ : y ∈ univ) :
      (window w L y - m'*L)^2 ≤ 2*(window w L y - m*L)^2 + 2*E^2 := by
    nlinarith only [h',sq_nonneg (window w L y - m*L - (m*L-m'*L))]
  have hs := sum_le_sum h₁
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,ZMod.card] at hs
  rw [variance,variance,div_le_iff₀ hq,add_mul,mul_assoc (2 : ℝ),div_mul_cancel₀ _ hq.ne',
    mul_comm (2*E^2)]
  exact hs

theorem layer_bound (hg : g ∈ q.divisors) [NeZero (q/g)]
    (hH : H ≤ q) (hK : K ≤ H) (x : Choice) (hx : x.valid H r K) (z a : ℕ) :
    layerVar q g z a x ≤
      2 * roof q (q/g) (z/g) (offset g z H) (K/g) H (a : ZMod (q/g))⁻¹ +
      2 * (2 * (H : ℝ)^2 / q)^2 := by
  have hp := Nat.pos_of_mem_divisors hg
  have hd := Nat.dvd_of_mem_divisors hg
  obtain ⟨hi,hL,_,hR⟩ := hx
  let s := stratum q g z x.i x.n x.R
  have h : |(s.card : ℝ)/(q/g : ℕ)*x.L - predSlope q g z x * x.L| ≤ 2 * (H : ℝ)^2 / q := by
    rw [predSlope,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact bias_le hg z hi hL (hR.trans hK)
  refine (shifted_energy (layer q g z a x) _ _ _ _ h).trans ?_
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) _
  change variance (fun v : ZMod q => occupancy s (z/g) (a : ZMod (q/g))⁻¹ v.val)
    ((s.card : ℝ)/(q/g : ℕ)) x.L ≤ _
  rw [period_variance (Nat.div_dvd_of_dvd hd)]
  exact roof_dominates (offset_mono _ _ (Nat.le_add_right _ _)) (offset_mono _ _ hi)
    (Nat.div_le_div_right hR) ((offset_small hp z H).trans hH)
    ((Nat.div_le_self K g).trans (hK.trans hH)) hL _ _

theorem layer_total (hd : Loss q D) (hK : K ≤ H) (hH : H ≤ q) (hk : H*K ≤ q)
    {A : Finset ℕ} (ha : Reduced q A) (hg : g ∈ q.divisors) (z : ℕ)
    (x : ℕ → Choice) (hx : ∀ a ∈ A, (x a).valid H r K) :
    ∑ a ∈ A, layerVar q g z a (x a) ≤
      80 * D^7 * H^2 * K + q * (2 * (2*(H : ℝ)^2/q)^2) := by
  have : NeZero (q/g) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos q)
    (Nat.dvd_of_mem_divisors hg)) (Nat.pos_of_mem_divisors hg)).ne'⟩
  have hc : A.card ≤ q := by
    simpa only [card_range] using card_le_card
      (show A ⊆ range q from fun a h => mem_range.mpr (ha a h).1)
  refine (sum_le_sum (s := A) fun a h => layer_bound hg hH hK _ (hx _ h) z a).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  linarith only [stratum_average hd hK hH hk ha hg z]

end BeyondBox.CommonFrequency
