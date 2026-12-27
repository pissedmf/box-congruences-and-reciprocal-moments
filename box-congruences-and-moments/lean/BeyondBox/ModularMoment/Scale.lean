module

public import BeyondBox.ModularMoment.Fourier

/-!
# Interpolation and extension of the normalized moments
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ModularMoment

variable {α : Type*} [Fintype α] {t p : ℕ} [NeZero p]
  (k : Fin t → ℕ) (a : α → ZMod p) (w : α → ℂ)

@[simp] theorem moment_zero : moment k a w 0 = 1 := by
  have hp : (p : ℝ) ≠ 0 := NeZero.ne _
  simp [moment, ZMod.card, hp]

theorem moment_nonneg (s : ℕ) : 0 ≤ moment k a w s :=
  div_nonneg (sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) (by positivity)

theorem convex (s : ℕ) :
    moment k a w (s+1) ^ 2 ≤ moment k a w s * moment k a w (s+2) := by
  unfold moment
  rw [div_pow, div_mul_div_comm, sq ((p:ℝ)^t)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun u => ‖polyWave k a w u‖ ^ s) (fun u => ‖polyWave k a w u‖ ^ (s+2))
  simp only [← pow_add, ← pow_mul, show s + (s+2) = 2*(s+1) by omega,
    mul_comm s 2, mul_comm (s+2) 2] at h
  exact h

/-- Once a log-convex sequence has overtaken a geometric majorant it
must keep increasing faster. This proof includes zero initial mass. -/
theorem steeper {M : ℕ → ℝ} (hm : ∀ n, 0 ≤ M n)
    (hc : ∀ n, M (n+1) ^ 2 ≤ M n * M (n+2))
    {B m : ℝ} (hB : M 0 ≤ B) (hu : 0 ≤ m) (s : ℕ)
    (hs : B * m^(s+1) < M (s+1)) : m * M s < M (s+1) := by
  induction s with
  | zero =>
    have hl : B * m < M 1 := by simpa using hs
    simpa [mul_comm] using (mul_le_mul_of_nonneg_right hB hu).trans_lt hl
  | succ s ih =>
    by_contra! hn
    have hl : B * m^(s+1) < M (s+1) := by
      rw [pow_succ, ← mul_assoc, mul_comm _ m] at hs
      exact lt_of_mul_lt_mul_left (hs.trans_le hn) hu
    have hpos : 0 < M (s+1) :=
      (mul_nonneg ((hm 0).trans hB) (pow_nonneg hu _)).trans_lt hl
    have he := (hc s).trans (mul_le_mul_of_nonneg_left hn (hm s))
    rw [sq, ← mul_assoc, mul_comm (M s) m] at he
    exact (mul_lt_mul_of_pos_right (ih hl) hpos).not_ge he

theorem below {M : ℕ → ℝ} (hm : ∀ n, 0 ≤ M n)
    (hc : ∀ n, M (n+1) ^ 2 ≤ M n * M (n+2))
    {B m : ℝ} (hB : M 0 ≤ B) (hu : 0 ≤ m) {s K : ℕ} (hs : s ≤ K)
    (hk : M K ≤ B * m^K) : M s ≤ B * m^s := by
  induction hs with
  | refl => exact hk
  | @step K _ ih =>
    apply ih
    cases K with
    | zero => simpa using hB
    | succ K =>
      by_contra! h
      have h' := steeper hm hc hB hu K h
      have hpos : 0 < M (K+1) :=
        (mul_nonneg ((hm 0).trans hB) (pow_nonneg hu _)).trans_lt h
      have hs : M (K+2) ≤ m * M (K+1) := by
        refine hk.trans ?_
        rw [pow_succ, ← mul_assoc, mul_comm _ m]
        exact mul_le_mul_of_nonneg_left h.le hu
      have he := (hc K).trans (mul_le_mul_of_nonneg_left hs (hm K))
      rw [sq, ← mul_assoc, mul_comm (M K) m] at he
      exact (mul_lt_mul_of_pos_right h' hpos).not_ge he

theorem polyWave_sq (u : Fin t → ZMod p) :
    ‖polyWave k a w u‖ ^ 2 ≤ (Fintype.card α : ℝ) * mass univ w := by
  refine (sum_norm_sq_le univ (fun x => w x * ZMod.stdAddChar
    (∑ j, a x ^ k j * u j))).trans_eq ?_
  simp [mass, AddChar.norm_apply]

/-- The critical estimate implies every integral moment, including
orders below criticality with the unchanged leading constant. -/
theorem all_orders {B : ℝ} {K : ℕ} (hB : 1 ≤ B)
    (hK : moment k a w K ≤ B * mass univ w ^ K) (s : ℕ) :
    moment k a w s ≤ B * (Fintype.card α : ℝ) ^ (s-K) * mass univ w ^ s := by
  rcases le_total s K with hs|hs
  · rw [Nat.sub_eq_zero_of_le hs, pow_zero, mul_one]
    exact below (moment_nonneg k a w) (convex k a w)
      (by rw [moment_zero]; exact hB) (mass_nonneg _ _) hs hK
  have hm := mass_nonneg univ w
  let X := (Fintype.card α : ℝ) * mass univ w
  calc
    _ ≤ moment k a w K * X^(s-K) := by
      unfold moment
      rw [div_mul_eq_mul_div, sum_mul]
      refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (by positivity)
      rw [show 2*s = 2*K + 2*(s-K) by omega, pow_add, pow_mul _ 2 (s-K)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) (polyWave_sq k a w u) _) (by positivity)
    _ ≤ (B * mass univ w ^ K) * X^(s-K) :=
      mul_le_mul_of_nonneg_right hK (by unfold X; positivity)
    _ = _ := by
      unfold X
      rw [mul_pow, show mass univ w ^ s = mass univ w ^ K * mass univ w ^ (s-K) by
        rw [← pow_add, Nat.add_sub_of_le hs]]
      ring

end BeyondBox.ModularMoment
