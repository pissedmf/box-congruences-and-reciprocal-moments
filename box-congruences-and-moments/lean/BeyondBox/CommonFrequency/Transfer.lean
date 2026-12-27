module

public import BeyondBox.CommonFrequency.Collapse
public import BeyondBox.CommonFrequency.Both
public import BeyondBox.CommonFrequency.Average

/-!
# From packet estimates to a maximal variance bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q g z H K r : ℕ} {A : Finset ℕ} {D Y : ℝ} [NeZero q]

theorem layer_packet (hg : g ∈ q.divisors) (hK : K ≤ H) (z : ℕ)
    {a : ℕ} (ha : a.Coprime q) (x : Choice) (hx : x.valid H r K) :
    layerVar q g z a x ≤
      2 * ((∑ d ∈ (q/g).divisors,
        bundle (q/g) ((q/g)/d) (z/g) (offset g z H) (K/g) H a) / ((q/g : ℕ) : ℝ)^2) +
      2 * (2 * (H : ℝ)^2 / q)^2 := by
  have hp := Nat.pos_of_mem_divisors hg
  have hd := Nat.dvd_of_mem_divisors hg
  have : NeZero (q/g) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd) hp).ne'⟩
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
  exact bundle_bound _ _ (ha.coprime_dvd_right (Nat.div_dvd_of_dvd hd))
    (offset_mono _ _ (Nat.le_add_right _ _)) (offset_mono _ _ hi)
    (Nat.div_le_div_right hR) hL

theorem packet_account (hd : Loss q D) (hK : K ≤ H) (hr : (H:ℝ)^2 ≤ D*q*r)
    (ha : Reduced q A) (hA : (A.card:ℝ) ≤ Y) (x : ℕ → Choice)
    (hx : ∀ a ∈ A, (x a).valid H r K) (hg : g ∈ q.divisors)
    (hb : ∀ d ∈ (q/g).divisors, ∑ a ∈ A,
      bundle (q/g) ((q/g)/d) (z/g) (offset g z H) (K/g) H a ≤
        512 * D^8 * ((q/g : ℕ):ℝ)^2 * r^2 * Y) :
    ∑ a ∈ A, layerVar q g z a (x a) ≤ 1032 * D^9 * r^2 * Y := by
  have hd' := hd.nn
  have hy := (Nat.cast_nonneg _).trans hA
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hQ : (0:ℝ) < (q/g : ℕ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd (NeZero.pos q)
      (Nat.dvd_of_mem_divisors hg)) (Nat.pos_of_mem_divisors hg)
  refine (sum_le_sum fun a h => layer_packet hg hK z (ha _ h).2 _ (hx a h)).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_div,sum_comm (s := A),sum_const,nsmul_eq_mul]
  have ht := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_right (hd.small (Nat.div_le_self _ _)) (by positivity))
  have h₁ : (∑ d ∈ (q/g).divisors, ∑ a ∈ A,
        bundle (q/g) ((q/g)/d) (z/g) (offset g z H) (K/g) H a) / ((q/g:ℕ):ℝ)^2 ≤
      512 * D^9 * r^2 * Y := by
    rw [div_le_iff₀ (by positivity)]
    exact hu.trans_eq (by ring)
  have h₂ : 2 * (H:ℝ)^2/q ≤ 2*D*r := by rw [div_le_iff₀ hp]; linarith only [hr]
  have h₃ := mul_le_mul hA (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h₂ 2) (by norm_num : (0:ℝ) ≤ 2)) (by positivity) hy
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd.one (show 2 ≤ 9 by decide))
    (show (0:ℝ) ≤ r^2*Y by positivity)
  linarith only [h₁,h₃,h₄]

theorem packet_transfer (hd : Loss q D) (hr : 0 < r) (hK : K ≤ H)
    (hscale : (H:ℝ)^2 ≤ D*q*r) (ha : Reduced q A) (hA : (A.card:ℝ) ≤ Y)
    (x : ℕ → Choice) (hx : ∀ a ∈ A, (x a).valid H r K)
    (hb : ∀ g ∈ q.divisors, ∀ d ∈ (q/g).divisors, ∑ a ∈ A,
      bundle (q/g) ((q/g)/d) (z/g) (offset g z H) (K/g) H a ≤
        512 * D^8 * ((q/g : ℕ):ℝ)^2 * r^2 * Y) :
    ∑ a ∈ A, V q z a (x a) ≤ 1032 * D^11 * Y := by
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  have hn := hd.nn
  have hy := (Nat.cast_nonneg _).trans hA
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
  have hu := sum_le_sum fun g hg => packet_account hd hK hscale ha hA x hx hg (hb g hg)
  rw [sum_const,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  refine (ht.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hd.small le_rfl) 2) (by positivity)).trans_eq ?_
  ring

end BeyondBox.CommonFrequency
