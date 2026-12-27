module

public import BeyondBox.HyperTranslate.Spectral

/-!
# Uniform arithmetic majorants for every conductor
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.HyperTranslate

open HyperCompletion
open Pairs.Targets (progression)

variable {q Q K : ℕ} [NeZero Q] {a : ℤ} {L : ℕ → ℝ} {E : ℕ → ℕ → ℝ}

def PointBound : Prop :=
  ∀ (m : ℕ) [NeZero m], 1 < m → ∀ a : ℤ, ∀ K : ℕ, 0 < K →
    ∀ n : ZMod m, ‖C a K n‖ ≤ (m.divisors.card:ℝ)^2 * √m

theorem inner_trivial (hw : PointBound) (h1 : 1 < Q) (a : ℤ) (hk : 0 < K) (H : ℕ) :
    innerMass a Q H K 2 ≤
      ((Q:ℝ)*(min H Q:ℕ))^2 * (((Q.divisors.card:ℝ)^2 * √Q)^2) := by
  let g := fun i : ZMod Q => ‖progression i H‖^2
  have hn : ∀ i, 0 ≤ g i := fun _ => sq_nonneg _
  have hm : 0 ≤ ∑ i ∈ univ.erase 0, g i := sum_nonneg fun i _ => hn i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hm (progression_energy Q H) 2) (sq_nonneg _))
  rw [sq (∑ i ∈ _, g i), sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [amplitude, norm_mul, norm_mul, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hw Q h1 a K hk _) 2)
    (by positivity)

def loss (L : ℕ → ℝ) (q : ℕ) :=
  2 * tauMax q ^ 2 + (64 * envelope budget q ^ 2 * tauMax q * L q + tauMax q ^ 4)

theorem subpower_loss (hl : Subpower L) : Subpower (loss L) :=
  ((Subpower.const (c:=2) (by norm_num)).mul (subpower_tauMax.pow 2)).add
    (((((Subpower.const (c:=64) (by norm_num)).mul
      (subpower_budget.envelope.pow 2)).mul subpower_tauMax).mul hl).add
      (subpower_tauMax.pow 4))

omit [NeZero Q] in
theorem tau_bound (h1 : 1 < Q) (hQ : Q ≤ q) :
    (Q.divisors.card:ℝ) ≤ tauMax q :=
  le_envelope (fun j => (j.divisors.card:ℝ)) h1.le (hQ.trans (Nat.le_self_pow (by decide : 2 ≠ 0) q))

omit [NeZero Q] in
theorem budget_bound (h1 : 1 < Q) (hQ : Q ≤ q) :
    budget Q ≤ envelope budget q :=
  le_envelope budget h1.le (hQ.trans (Nat.le_self_pow (by decide : 2 ≠ 0) q))

def axisPrice (q H K : ℕ) : ℝ := (H:ℝ)^2 * q/K + H^4/(K:ℝ)^2

theorem axis_common (h1 : 1 < Q) (hQ : Q ≤ q) (a : ℤ) (hk : 0 < K) (hK : K ≤ q) (H : ℕ) :
    spectral a Q H K 2 ≤ 2 * tauMax q ^ 2 * ((Q:ℝ)^2 * axisPrice q H K) +
      innerMass a Q H K 2 := by
  have hu : (H:ℝ)^2 ≤ (H:ℝ)^2 * q/K :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hK) (sq_nonneg _))
  refine (axis_bound h1 a hk H).trans (add_le_add_left ?_ _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Nat.cast_nonneg _) (tau_bound h1 hQ) 2) (by positivity)).trans ?_
  rw [mul_comm 2 (tauMax q ^ 2), mul_assoc (tauMax q ^ 2) 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold axisPrice
  have hw : 0 ≤ (H:ℝ)^4 * Q^2/K^2 := by positivity
  simp only [div_eq_mul_inv] at hu hw ⊢
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (Q:ℝ)), hw]

theorem inner_short_common (hl : Subpower L) (h : ShortBound L E)
    (h1 : 1 < Q) (hQ : Q ≤ q) (ha : IsCoprime a (Q:ℤ)) (hk : 0 < K)
    (he : 0 ≤ E Q K) (H : ℕ) {V : ℝ}
    (hv : ((min H Q:ℕ):ℝ)^4 * E Q K ≤ (Q:ℝ)^2 * V) :
    innerMass a Q H K 2 ≤ 64 * envelope budget q ^ 2 * tauMax q * L q *
      ((Q:ℝ)^2 * ((H:ℝ)^2*q/K + V)) := by
  have hq := h1.le.trans hQ
  have hm := subpower_tauMax.pos hq
  have hn := hl.pos hq
  have hb : 0 ≤ budget Q := Nat.cast_nonneg _
  have hd := subpower_budget.envelope.pos hq
  refine (inner_second hl h h1 hQ ha hk he H).trans ?_
  rw [← mul_assoc (budget Q ^ 2), show 64 * envelope budget q ^ 2 * tauMax q * L q =
    (envelope budget q ^ 2 * (16*tauMax q * L q))*4 by ring, mul_assoc _ (4:ℝ)]
  refine mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hb (budget_bound h1 hQ) 2) (by positivity)) ?_ (by positivity) (by positivity)
  have hmain : ((2:ℝ)*Q*(min H Q:ℕ))^2 * Q/K ≤ ((2:ℝ)*Q*H)^2 * q/K := by
    gcongr
    exact min_le_left _ _
  have herr := mul_nonneg (show 0 ≤ ((min H Q:ℕ):ℝ)^4 by positivity) he
  simp only [div_eq_mul_inv] at hmain ⊢
  linarith only [hmain, hv, herr]

theorem inner_weil_common (hw : PointBound) (h1 : 1 < Q) (hQ : Q ≤ q)
    (a : ℤ) (hk : 0 < K) (H : ℕ) :
    innerMass a Q H K 2 ≤ tauMax q ^ 4 * ((Q:ℝ)^2 * ((H:ℝ)^2 * Q)) := by
  refine (inner_trivial hw h1 a hk H).trans ?_
  rw [mul_pow _ (√(Q:ℝ)), sq_sqrt (Nat.cast_nonneg Q)]
  have hh : ((Q:ℝ)*(min H Q:ℕ))^2 * (((Q.divisors.card:ℝ)^2)^2*Q) ≤
      ((Q:ℝ)*H)^2 * ((tauMax q ^ 2)^2 * Q) := by
    have ht := tau_bound h1 hQ
    gcongr
    exact min_le_left _ _
  exact hh.trans_eq (by ring)

theorem combine_second (hl : Subpower L) (h1 : 1 < Q) (hQ : Q ≤ q) (a : ℤ)
    (hk : 0 < K) (hK : K ≤ q) (H : ℕ) {V : ℝ}
    (hv : axisPrice q H K ≤ V)
    (h : innerMass a Q H K 2 ≤ 64 * envelope budget q ^ 2 * tauMax q * L q *
        ((Q:ℝ)^2 * V) ∨ innerMass a Q H K 2 ≤ tauMax q ^ 4 * ((Q:ℝ)^2 * V)) :
    spectral a Q H K 2 ≤ loss L q * ((Q:ℝ)^2 * V) := by
  have hq := h1.le.trans hQ
  have hm := subpower_tauMax.pos hq
  have hn := hl.pos hq
  have hb := subpower_budget.envelope.pos hq
  have hv' : 0 ≤ V := (show 0 ≤ axisPrice q H K by unfold axisPrice; positivity).trans hv
  refine (axis_common h1 hQ a hk hK H).trans ?_
  rw [loss, add_mul, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) (by positivity)) ?_
  rcases h with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · exact h.trans (le_add_of_nonneg_left (by positivity))

end BeyondBox.HyperTranslate
