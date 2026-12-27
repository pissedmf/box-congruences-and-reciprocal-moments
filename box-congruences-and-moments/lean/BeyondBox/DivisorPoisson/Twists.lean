module

public import BeyondBox.DivisorPoisson.Suppression
public import BeyondBox.DivisorPoisson.Growth

/-!
# The individual prime phase estimate at all nonresonant vectors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Real DivisorProfile

namespace Rates

variable {r k J : ℕ} {b C c X : ℝ} (p : Rates r b C)

theorem dot_bound {ξ : Fin p.m → ℝ} (hξ : ∀ i, ξ i ∈ bandSet k)
    (v : Fin p.m → Fin (r+1)) :
    |column r v ⬝ᵥ ξ| ≤ p.m * (r:ℝ) * (2:ℝ)^k := by
  rw [dotProduct]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum
    (g := fun _ => (r:ℝ)/2 * 2^(k+1)) ?_) ?_)
  · intro i _
    rw [abs_mul]
    exact mul_le_mul (abs_digit _ _) (hξ i).2 (abs_nonneg _) (by positivity)
  · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, pow_succ]
    exact le_of_eq (by ring)

theorem Regime.slow_bound {p : Rates r b C} (hg : p.Regime c J)
    (hX : 1 < X) {j : Fin J} (hj : j ∈ p.active J)
    {u : ℝ} (hu : p.cutoff j < |u|) :
    C / (|u / log X| * p.edge X (j.val+1)) ≤ p.tolerance / 2 := by
  have hlu : 0 < |u| := (exp_pos _).trans hu
  have hL := log_pos hX
  have hpos : 0 < |u / log X| * p.edge X (j.val+1) := by
    rw [abs_div,abs_of_pos hL]
    exact mul_pos (div_pos hlu hL) (p.edge_pos hX _)
  have he : |u / log X| * p.edge X (j.val+1) =
      |u| * exp (-p.B * ((j.val:ℝ)+1)) := by
    rw [abs_div, abs_of_pos hL, edge, ← mul_assoc, div_mul_cancel₀ _ hL.ne']
    push_cast
    rfl
  have hj' : (J:ℝ) ≤ (p.m+24:ℝ) * j.val := by exact_mod_cast (p.mem_active j).mp hj
  have ha : 0 < p.A - p.B := sub_pos.mpr (lt_trans
    (by nlinarith [p.hB,p.hb] : p.B < b*p.B) p.size)
  have hb : (p.A-p.B)/(p.m+24:ℝ)*J ≤ (p.A-p.B)*j.val := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hj' ha.le]
  have hl : 2*C / p.tolerance ≤ |u / log X| * p.edge X (j.val+1) := by
    rw [he]
    refine hg.slow.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu.le (exp_pos _).le))
    rw [cutoff, ← exp_add, exp_le_exp]
    linarith
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith [(div_le_iff₀ p.tolerance_pos).mp hl]

theorem Regime.twists {p : Rates r b C} (hg : p.Regime c (p.depth k))
    (H : Harper C c) (hX : 1 ≤ log X) (hX' : 1 < X)
    (h : (2:ℝ)^k ≤ (log X)^b) : p.Twisted (k := k) (p.block X) X := by
  intro j hj ξ hξ v hv
  let a := p.edge X (j.val+1)
  let y := p.edge X j.val
  let u := column r v ⬝ᵥ ξ
  let t := u / log X
  have ht : t ≠ 0 := div_ne_zero (abs_pos.mp ((exp_pos _).trans hv)) (log_pos hX').ne'
  have ht' : |t| ≤ p.m * (r:ℝ) * exp (p.A * (p.depth k + 1 : ℝ)) := by
    unfold t
    rw [abs_div, abs_of_pos (log_pos hX')]
    exact (div_le_self (abs_nonneg _) hX).trans
      ((p.dot_bound hξ v).trans (mul_le_mul_of_nonneg_left (p.radius_upper k) (by positivity)))
  have hmin := p.edge_minimum hX' h
  have ha : exp (p.speed * p.depth k) ≤ a :=
    hmin.trans (p.edge_anti hX' (Nat.succ_le_of_lt j.isLt))
  have hw : 1 ≤ harmonic (p.block X j) := by
    have hh := (abs_le.mp (p.block_harmonic H hX' (hg.prime.trans hmin) hj)).1
    linarith [p.wide]
  have hs : ‖∑ q ∈ primeRange a y, (q:ℂ)⁻¹ * phase (-t * log q)‖ ≤ p.tolerance := by
    have hh := H.twisted a y t (hg.prime.trans ha) (p.edge_anti hX' (Nat.le_succ _)) ht
    exact hh.trans ((add_le_add (hg.slow_bound hX' hj hv)
      (hg.fast_bound H.rate ha ht')).trans (by linarith))
  have he : (∑ q, (rate (p.block X j) q:ℂ) *
      phase (-u * (log q.val / log X))) =
      ∑ q ∈ primeRange a y, (q:ℂ)⁻¹ * phase (-t * log q) := by
    rw [show primeRange a y = p.block X j by rw [block, ite_eq_left hj]]
    conv_rhs => rw [← sum_attach]
    refine sum_congr rfl fun q _ => ?_
    simp only [rate, NNReal.coe_inv, NNReal.coe_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [show -u * (log q.val / log X) = -t * log q.val by unfold t; ring]
  rw [he]
  exact hs.trans (le_mul_of_one_le_left p.tolerance_pos.le hw)

end Rates

end BeyondBox.DivisorPoisson
