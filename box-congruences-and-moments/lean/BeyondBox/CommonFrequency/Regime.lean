module

public import BeyondBox.CommonFrequency.Loss

/-!
# Simultaneous power ranges for a modulus and all tested sides
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

/-- The side lengths can vary by a factor G in either direction.
The applications use G equal to an arbitrarily small positive power of P. -/
structure Regime (q H K r : ℕ) (P G : ℝ) : Prop where
  one : 1 ≤ P
  loss : 2064 ≤ G
  small : G^3 ≤ P^2
  size : (q:ℝ) = P^31
  hlow : P^20 ≤ G*H
  hhigh : (H:ℝ) ≤ G*P^20
  klow : P^9 ≤ G*K
  khigh : (K:ℝ) ≤ G*P^9
  half : K ≤ 2*r
  target : r ≤ K

namespace Regime

variable {q H K r : ℕ} {P G : ℝ} (h : Regime q H K r P G)
include h

theorem pos : 0 < P := zero_lt_one.trans_le h.one

theorem large : 1 ≤ G := (by norm_num : (1:ℝ) ≤ 2064).trans h.loss

theorem gp : 0 < G := zero_lt_one.trans_le h.large

theorem hr : 0 < r := by
  have hp := h.pos
  by_contra! e
  have hK : K = 0 := by have := h.half; omega
  have hf := h.klow
  rw [hK,Nat.cast_zero,mul_zero] at hf
  exact not_lt_of_ge hf (by positivity)

theorem hk : K ≤ H := by
  have hh : G^2 ≤ P^2 := (pow_le_pow_right₀ h.large (by decide : 2 ≤ 3)).trans h.small
  have hp := h.pos
  have hg := h.gp
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_left _ hg
  calc
    _ ≤ G*(G*P^9) := mul_le_mul_of_nonneg_left h.khigh hg.le
    _ = G^2*P^9 := by ring
    _ ≤ P^2*P^9 := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = P^11 := by ring
    _ ≤ P^20 := pow_le_pow_right₀ h.one (by decide)
    _ ≤ _ := h.hlow

theorem product : 2*H*K ≤ q := by
  have hp := h.pos
  have hg := h.gp
  have ht : 2*G^2 ≤ P^2 := calc
    _ ≤ G*G^2 := mul_le_mul_of_nonneg_right (by linarith [h.loss]) (sq_nonneg _)
    _ = G^3 := by ring
    _ ≤ _ := h.small
  have he : 2*(H:ℝ)*K ≤ q := calc
    _ ≤ 2*(G*P^20)*(G*P^9) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h.hhigh (by norm_num)) h.khigh
        (Nat.cast_nonneg _) (by positivity)
    _ = 2*G^2*P^29 := by ring
    _ ≤ P^2*P^29 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [h.size]; ring
  exact_mod_cast he

theorem upper : 2*H ≤ q :=
  (Nat.le_mul_of_pos_right _ (h.hr.trans_le h.target)).trans h.product

theorem side : H ≤ q := (show H ≤ 2*H by omega).trans h.upper

theorem product_one : H*K ≤ q :=
  (Nat.mul_le_mul_right _ (show H ≤ 2*H by omega)).trans h.product

theorem scale : ((2*H:ℕ):ℝ)^2 * K ≤ G^4*q*r^2 := by
  have hp := h.pos
  have hg := h.gp
  have hl : (K:ℝ) ≤ 2*r := by exact_mod_cast h.half
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ (2*(G*P^20))^2*K := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h.hhigh (by norm_num)) 2)
      (Nat.cast_nonneg _)
    _ = (4*G^2*q*K)*P^9 := by rw [h.size]; ring
    _ ≤ (4*G^2*q*K)*(G*K) := mul_le_mul_of_nonneg_left h.klow (by positivity)
    _ = (4*G^3*q)*(K:ℝ)^2 := by ring
    _ ≤ (4*G^3*q)*(2*(r:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2) (by positivity)
    _ = 16*(G^3*q*r^2) := by ring
    _ ≤ G*(G^3*q*r^2) := mul_le_mul_of_nonneg_right (by linarith [h.loss]) (by positivity)
    _ = _ := by ring

theorem scale_one : (H:ℝ)^2*K ≤ G^4*q*r^2 := by
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (show H ≤ 2*H by omega)) _) (Nat.cast_nonneg _)).trans h.scale

end Regime


end BeyondBox.CommonFrequency
