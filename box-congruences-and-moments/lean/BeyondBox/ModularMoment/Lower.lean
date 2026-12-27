module

public import BeyondBox.ModularMoment.Fourier

/-!
# The interval forces each individual degree factor
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ModularMoment

variable {α : Type*} [Fintype α] {t p N s : ℕ} [NeZero p]

/-- The separate cost of each modular equation. -/
def loss (k : Fin t → ℕ) (N p : ℕ) : ℝ :=
  ∏ j, max 1 ((N : ℝ) ^ k j / p)

theorem one_le_loss (k : Fin t → ℕ) (N p : ℕ) : 1 ≤ loss k N p :=
  one_le_prod₀ fun _ _ => le_max_left _ _

/-- Orthogonality and a support bound give a lower bound independently
of injectivity of the list. -/
theorem support_lower (k : Fin t → ℕ) (a : α → ZMod p)
    (S : Finset (Fin t → ZMod p)) (hS : ∀ x : Fin s → α, values k a x ∈ S) :
    (Fintype.card α : ℝ) ^ (2*s) ≤ (S.card : ℝ) * moment k a (fun _ => 1) s := by
  rw [moment_eq_profile]
  let g := profile (univ : Finset (Fin s → α)) (values k a) (wt (fun _ => 1))
  have ht : ∑ ν ∈ S, g ν = (Fintype.card α : ℂ)^s := by
    unfold g profile fibre
    rw [sum_fiberwise_of_maps_to (fun x _ => hS x)]
    simp [wt]
  have hm : mass S g ≤ mass univ g :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ ((sum_norm_sq_le S g).trans
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)))
  rw [ht, norm_pow, Complex.norm_natCast, mul_comm 2 s, pow_mul]

/-- The positive interval, indexed before reduction. -/
def interval (p N : ℕ) (i : Fin N) : ZMod p := ↑(i.val + 1)

def coordinate (p N s d : ℕ) : Finset (ZMod p) :=
  (range (s * N^d + 1)).image Nat.cast

omit [NeZero p] in
theorem interval_mem (k : Fin t → ℕ) (x : Fin s → Fin N) :
    values k (interval p N) x ∈ Fintype.piFinset
      (fun j => coordinate p N s (k j)) := by
  refine Fintype.mem_piFinset.mpr fun j => ?_
  refine mem_image.mpr ⟨∑ i, ((x i).val + 1)^k j, mem_range.mpr ?_, ?_⟩
  · apply Nat.lt_succ_of_le
    refine (sum_le_sum fun i _ => Nat.pow_le_pow_left (x i).isLt (k j)).trans_eq ?_
    simp
  · simp [values, interval]

theorem coordinate_cost (hN : 0 < N) (s d : ℕ) :
    ((coordinate p N s d).card : ℝ) * max 1 ((N:ℝ)^d / p) ≤
      (s+1 : ℝ) * (N:ℝ)^d := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hn : 1 ≤ (N:ℝ)^d := one_le_pow₀ (Nat.one_le_cast.mpr hN)
  rcases le_total ((N:ℝ)^d / p) 1 with h|h
  · rw [max_eq_left h, mul_one]
    have he : (coordinate p N s d).card ≤ s * N^d + 1 :=
      card_image_le.trans_eq (card_range _)
    refine (Nat.cast_le (α:=ℝ) |>.mpr he).trans ?_
    push_cast
    rwa [add_mul, one_mul, add_le_add_iff_left]
  · rw [max_eq_right h]
    have he : (coordinate p N s d).card ≤ p :=
      (card_le_univ _).trans_eq (ZMod.card p)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he)
      (by positivity : 0 ≤ (N:ℝ)^d / p)).trans ?_
    rw [mul_div_cancel₀ _ hp.ne']
    exact le_mul_of_one_le_left (by positivity) (by simp)

theorem interval_support (k : Fin t → ℕ) (hN : 0 < N) (s : ℕ) :
    ((Fintype.piFinset (fun j => coordinate p N s (k j))).card : ℝ) * loss k N p ≤
      (s+1 : ℝ)^t * (N:ℝ)^(∑ j, k j) := by
  rw [loss, Fintype.card_piFinset, Nat.cast_prod, ← prod_mul_distrib]
  refine (prod_le_prod₀ (fun j _ => mul_nonneg (Nat.cast_nonneg _)
    (zero_le_one.trans (le_max_left _ _))) (fun j _ => coordinate_cost hN s (k j))).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum]

/-- Sharpness with explicit constant. For `s ≥ ∑ k`, each higher moment
has the same degree-by-degree loss as the critical one. -/
theorem interval_lower (k : Fin t → ℕ) (hN : 0 < N) (hs : ∑ j, k j ≤ 2*s) :
    (N:ℝ)^(2*s - ∑ j, k j) * loss k N p ≤
      (s+1 : ℝ)^t * moment k (interval p N) (fun _ => 1) s := by
  have h := support_lower k (interval p N) _ (fun x : Fin s → Fin N => interval_mem k x)
  rw [Fintype.card_fin] at h
  have hm : 0 ≤ moment k (interval p N) (fun _ => 1) s :=
    div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hN : (0:ℝ) < N) (∑ j, k j))
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hs]
  refine (mul_le_mul_of_nonneg_right h (zero_le_one.trans (one_le_loss k N p))).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (interval_support k hN s) hm).trans_eq (by ring)

end BeyondBox.ModularMoment
