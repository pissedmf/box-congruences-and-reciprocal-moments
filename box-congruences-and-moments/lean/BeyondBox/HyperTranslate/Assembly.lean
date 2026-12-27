module

public import BeyondBox.HyperTranslate.Period
public import BeyondBox.HyperTranslate.Spectral
public import BeyondBox.HyperTranslate.Counting
public import BeyondBox.HyperCompletion.Expansion

/-!
# Parseval for each conductor and recombination of all conductors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion
open Pairs.Targets (char)

variable {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℤ} {H K : ℕ}

theorem star_parseval (q : ℕ) [NeZero q] (a : ℤ) (H K : ℕ) :
    (∑ x : ZMod Q, ∑ y, ‖Dstar q a H K x y‖^2) = spectral a Q H K 2 / (q:ℝ)^2 := by
  change (∑ x : ZMod Q, ∑ y, ‖plane (amplitude a H K) x y / ((q:ℂ)*Q)‖^2) = _
  simp only [norm_div, norm_mul, Complex.norm_natCast, div_pow, ← sum_div]
  rw [plane_parseval, spectral, mul_pow]
  have hQ : (Q:ℝ) ≠ 0 := NeZero.ne _
  field_simp

theorem part_parseval (a : ℤ) (H K : ℕ) (d : ↥(conductors q)) :
    (∑ x : ZMod q, ∑ y, ‖part a H K x y d‖^2) =
      spectral a d.val H K 2 / (d.val:ℝ)^2 := by
  unfold part
  rw [plane_red (conductor_dvd d) (fun x y => ‖Dstar q a H K x y‖^2), star_parseval]
  have hq : (q:ℝ) ≠ 0 := NeZero.ne _
  have hQ : (d.val:ℝ) ≠ 0 := NeZero.ne _
  field_simp

def second (a : ℤ) (q H K : ℕ) : ℝ :=
  ∑ x ∈ range q, ∑ y ∈ range q, delta a q H H K x y ^ 2

theorem second_disc (a : ℤ) (H K : ℕ) :
    second a q H K =
      ∑ x : ZMod q, ∑ y, ‖(disc a H K x y:ℂ)‖^2 := by
  unfold second
  simp only [delta_eq_disc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← sum_range_zmod]
  exact sum_congr rfl fun x _ => sum_range_zmod (fun y => disc a H K (x:ZMod q) y ^ 2)

theorem conductor_count (q : ℕ) :
    ((univ : Finset ↥(conductors q)).card:ℝ) ≤ q.divisors.card := by
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun d : ↥(conductors q) => d.val)
    ?_ Subtype.val_injective.injOn)
  exact fun d _ => (mem_erase.mp d.property).2

theorem second_le (hq : 1 < q) (ha : IsCoprime a (q:ℤ)) (hk : 0 < K)
    {V : ℝ} (hV : 0 ≤ V)
    (h : ∀ d : ↥(conductors q), spectral a d.val H K 2 ≤ (d.val:ℝ)^2 * V) :
    second a q H K ≤ (q.divisors.card:ℝ)^2 * V := by
  let D := (univ : Finset ↥(conductors q))
  have ht (x y : ZMod q) : ‖(disc a H K x y : ℂ)‖^2 ≤
      (D.card:ℝ)*∑ d ∈ D, ‖part a H K x y d‖^2 := by
    rw [discrepancy_expansion hq ha H hk]
    exact BoxMoments.sum_norm_sq_le _ _
  rw [second_disc]
  refine (sum_le_sum (fun x _ => sum_le_sum (fun y _ => ht x y))).trans ?_
  simp only [← mul_sum]
  have hs : (∑ x : ZMod q, ∑ y : ZMod q, ∑ d ∈ D, ‖part a H K x y d‖^2) =
      ∑ d ∈ D, ∑ x : ZMod q, ∑ y, ‖part a H K x y d‖^2 := by
    have hu (x : ZMod q) := sum_comm (s:=univ) (t:=D)
      (f:=fun (y : ZMod q) d => ‖part a H K x y d‖^2)
    simp_rw [hu]
    exact sum_comm
  rw [hs]
  have hd (d : ↥(conductors q)) (_ : d ∈ D) :
      (∑ x : ZMod q, ∑ y, ‖part a H K x y d‖^2) ≤ V := by
    rw [part_parseval, div_le_iff₀ (by have := conductor_lt d; positivity), mul_comm]
    exact h d
  refine (mul_le_mul_of_nonneg_left (common_bound hd) (Nat.cast_nonneg D.card)).trans ?_
  rw [← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (conductor_count q) _) hV

end BeyondBox.HyperTranslate
