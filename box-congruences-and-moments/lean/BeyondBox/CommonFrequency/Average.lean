module

public import BeyondBox.CommonFrequency.Choice

/-!
# The unconditional maximal mean-square estimate for arbitrary windows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q H K r z a : ℕ} {D : ℝ} [NeZero q]

theorem V_split (ha : a.Coprime q) (z : ℕ) (x : Choice) (hR : 0 < x.R) :
    (x.R : ℝ)^2 * V q z a x ≤
      q.divisors.card * ∑ g ∈ q.divisors, layerVar q g z a x := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hr : (0 : ℝ) < x.R := by exact_mod_cast hR
  let S := Ioc (z+x.i) (z+x.i+x.n)
  have hE (y : ZMod q) :
      x.R * (window (row S x.R a) x.L y - (x.n : ℝ) / q * x.L) =
      ∑ g ∈ q.divisors, (window (layer q g z a x) x.L y - predSlope q g z x * x.L) := by
    rw [mul_sub,sum_sub_distrib]
    congr 1
    · unfold S window
      simp only [row_split ha]
      rw [sum_comm (s := q.divisors),mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_div,mul_div_cancel₀ _ hr.ne']
      rfl
    · simp only [predSlope,← sum_mul,← sum_div,← Nat.cast_sum,countRows_total]
      ring
  have h (y : ZMod q) (_ : y ∈ univ) :
      (x.R : ℝ)^2 * (window (row S x.R a) x.L y - (x.n : ℝ) / q * x.L)^2 ≤
      (q.divisors.card : ℝ) * ∑ g ∈ q.divisors,
        (window (layer q g z a x) x.L y - predSlope q g z x * x.L)^2 := by
    rw [← mul_pow,hE]
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq q.divisors (fun _ => (1 : ℝ))
        (fun g => window (layer q g z a x) x.L y - predSlope q g z x * x.L)
  have ht := sum_le_sum h
  rw [← mul_sum,← mul_sum,sum_comm (s := univ) (t := q.divisors)] at ht
  unfold V layerVar variance
  rw [← sum_div,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht hq.le

theorem mean_scale (hd : Loss q D) (hr : 0 < r) (hK : r ≤ K)
    (hscale : (H : ℝ)^2 * K ≤ D*q*r^2) :
    80 * D^7 * H^2 * K + q * (2 * (2*(H : ℝ)^2/q)^2) ≤
      88 * D^8 * q * r^2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  have hn := hd.nn
  have hm : (H : ℝ)^2 ≤ D*q*r := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc _ (r : ℝ),← sq]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) (sq_nonneg _)).trans hscale
  have hb : 2*(H : ℝ)^2/q ≤ 2*D*r := by
    rw [div_le_iff₀ hq]
    linarith only [hm]
  have hpow : D^2 ≤ D^8 := pow_le_pow_right₀ hd.one (by decide)
  have h₁ := mul_le_mul_of_nonneg_left hscale (show (0:ℝ) ≤ 80 * D^7 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2)
    (show (0:ℝ) ≤ 2 * q by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hpow (show (0:ℝ) ≤ 8*q*r^2 by positivity)
  linarith only [h₁,h₂,h₃]

/-- The window is fixed. Every other choice, including the target length,
may depend on the multiplier. In particular the result applies to maximizers. -/
theorem unconditional (hd : Loss q D) (hr : 0 < r) (hrK : r ≤ K)
    (hK : K ≤ H) (hH : H ≤ q) (hk : H*K ≤ q)
    (hscale : (H : ℝ)^2 * K ≤ D*q*r^2) {A : Finset ℕ}
    (ha : Reduced q A) (z : ℕ) (x : ℕ → Choice)
    (hx : ∀ a ∈ A, (x a).valid H r K) :
    ∑ a ∈ A, V q z a (x a) ≤ 88 * D^10 * q := by
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  have hn := hd.nn
  have h (a : ℕ) (ha' : a ∈ A) : (r : ℝ)^2 * V q z a (x a) ≤
      q.divisors.card * ∑ g ∈ q.divisors, layerVar q g z a (x a) := by
    have h' := (hx a ha').2.2.1
    refine le_trans ?_ (V_split (ha a ha').2 z _ (hr.trans_le h'))
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr h') _) ?_
    unfold V variance
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have ht := sum_le_sum h
  rw [← mul_sum,← mul_sum,sum_comm (s := A) (t := q.divisors)] at ht
  have hb (g : ℕ) (hg : g ∈ q.divisors) :=
    (layer_total hd hK hH hk ha hg z x hx).trans (mean_scale hd hr hrK hscale)
  have hu := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  refine (ht.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hd.small le_rfl) 2) (by positivity)).trans_eq ?_
  ring

end BeyondBox.CommonFrequency
