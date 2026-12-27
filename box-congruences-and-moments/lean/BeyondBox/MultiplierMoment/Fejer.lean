module

public import BeyondBox.MultiplierMoment.Polynomial

/-!
# Positive finite Fourier interpolation on the mesh
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


open BeyondBox.Pairs.Targets
open scoped ComplexConjugate

variable {U : ℕ} [NeZero U] {x δ : ℝ}

def carrier (x : ℝ) (k : ℕ) := phase (-(k * x))

def kernel (U : ℕ) [NeZero U] (x : ℝ) (n : ℕ) : ℝ :=
  ‖poly U (range U) (carrier x) n‖^2 / (U : ℝ)^2

theorem kernel_nonneg (U : ℕ) [NeZero U] (x : ℝ) (n : ℕ) : 0 ≤ kernel U x n := by
  unfold kernel; positivity

theorem kernel_sum (U : ℕ) [NeZero U] (x : ℝ) :
    ∑ z ∈ initial U, kernel U x (z.toNat - 1) = 1 := by
  rw [shifted_sum U (kernel U x)]
  unfold kernel
  rw [← sum_div, poly_energy (Subset.refl _)]
  simp only [carrier, phase_norm, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, ← sq]
  have hu := NeZero.pos U
  exact div_self (by positivity)

theorem carrier_poly (U : ℕ) [NeZero U] (x : ℝ) (n : ℕ) :
    poly U (range U) (carrier x) n =
      ∑ k ∈ range U, phase (n / (U : ℝ) - x) ^ k := by
  refine sum_congr rfl fun k _ => ?_
  rw [carrier, tone, ← phase_product, ← phase_add, ← sub_eq_add_neg, ← mul_sub]
  have he (y : ℝ) : phase ((k : ℝ) * y) = phase y ^ k := by
    rw [phase, phase, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  exact he _

theorem kernel_tail {n : ℕ} (hl : δ ≤ |n / (U : ℝ) - x|)
    (hu : |n / (U : ℝ) - x| ≤ 1 - δ) (hd : 0 < δ) :
    kernel U x n ≤ δ⁻¹ ^ 2 / (U : ℝ)^2 := by
  let p := phase (n / (U : ℝ) - x)
  have hh : 2 * δ ≤ ‖p - 1‖ := phase_far hl hu hd
  have hp : ‖p‖ = 1 := phase_norm _
  have he : ‖∑ k ∈ range U, p ^ k‖ * ‖p - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hp, one_pow, norm_one]; norm_num
  have h1 := mul_le_mul_of_nonneg_left hh (norm_nonneg (∑ k ∈ range U, p ^ k))
  rw [kernel, carrier_poly]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (sq_nonneg _)
  rw [← one_div, le_div_iff₀ hd]
  change ‖∑ k ∈ range U, p ^ k‖ * δ ≤ 1
  linarith

def rotate (U : ℕ) [NeZero U] (m k : ℕ) := ((k : ZMod U) + (m : ZMod U)).val

theorem rotate_sum {G : Type*} [AddCommMonoid G] (U : ℕ) [NeZero U] (m : ℕ) (g : ℕ → G) :
    (∑ k ∈ range U, g (rotate U m k)) = ∑ l ∈ range U, g l := by
  refine sum_bij (fun k _ => rotate U m k) (fun k _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_
    (fun _ _ => rfl)
  · intro k hk l hl he
    have h := add_right_cancel (ZMod.val_injective U he)
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hk), ZMod.val_natCast_of_lt (mem_range.mp hl)]
      using congrArg ZMod.val h
  intro l hl
  exact ⟨((l : ZMod U) - (m : ZMod U)).val, mem_range.mpr (ZMod.val_lt _), by
    rw [rotate, ZMod.natCast_zmod_val, sub_add_cancel, ZMod.val_natCast_of_lt (mem_range.mp hl)]⟩

theorem rotated_tone (U : ℕ) [NeZero U] (m k n : ℕ) :
    tone U (rotate U m k) n * conj (tone U m n) = tone U k n := by
  rw [tone_neg, tone, tone, rotate, ZMod.natCast_zmod_val, add_mul, ← addition, add_neg_cancel_right]

theorem kernel_expand (U : ℕ) [NeZero U] (x : ℝ) (n : ℕ) :
    (U : ℂ)^2 * kernel U x n = ∑ m ∈ range U, ∑ k ∈ range U,
      tone U k n * phase (((m : ℝ) - rotate U m k) * x) := by
  have he (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hu := NeZero.pos U
  rw [kernel, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_natCast,
    mul_div_cancel₀ _ (by positivity), he, poly, map_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_mul, ← rotate_sum U m]
  refine sum_congr rfl fun k _ => ?_
  have h1 : carrier x (rotate U m k) * conj (carrier x m) =
      phase (((m : ℝ) - rotate U m k) * x) := by
    rw [carrier, carrier, conj_phase, ← phase_add]
    congr 1
    ring
  rw [map_mul, mul_mul_mul_comm, rotated_tone, h1]

def feed (U : ℕ) [NeZero U] (s : Finset ℤ) (a : ℤ → ℂ) (θ : ℤ → ℝ) (n : ℕ) :=
  ∑ j ∈ s, a j * kernel U (θ j) n

def fourierCoeff (U : ℕ) [NeZero U] (s : Finset ℤ) (a : ℤ → ℂ) (θ : ℤ → ℝ) (k : ℕ) :=
  ∑ m ∈ range U, ∑ j ∈ s, a j * phase (((m : ℝ) - rotate U m k) * θ j)

theorem feed_expand (U : ℕ) [NeZero U] (s : Finset ℤ) (a : ℤ → ℂ) (θ : ℤ → ℝ) (n : ℕ) :
    (U : ℂ)^2 * feed U s a θ n = poly U (range U) (fourierCoeff U s a θ) n := by
  rw [feed, mul_sum]
  simp_rw [mul_left_comm ((U : ℂ)^2), kernel_expand, mul_sum]
  unfold poly fourierCoeff
  simp only [mul_sum]
  rw [sum_comm (s := s)]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

end BeyondBox.MultiplierMoment
