module

public import BeyondBox.Sparse.Net

/-!
# The weight perturbation and logarithmic loss

All constants here are explicit. The exponent of the cost of perturbing
weights is the total measured dimension times the mesh error.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox

variable {α W : Type*} [AddCommGroup W] [Finite W] (A : Finset α) (f : α → W)

theorem phi_upper {t : ℝ} (ht : 0 ≤ t) : phi A f t ≤ A.card := by
  obtain ⟨T,b,h⟩ := phi_attained A f t
  rw [h, div_le_iff₀ (Lattice.charge_pos _ _)]
  exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Cut.charge_ge_one _ ht))

theorem phi_change {s t δ : ℝ} (hd : 0 ≤ δ) (h : t ≤ s + δ) :
    phi A f s ≤ (Nat.card W : ℝ)^δ * phi A f t := by
  obtain ⟨T,b,he⟩ := phi_attained A f s
  have hh : Lattice.charge T t ≤ Lattice.charge T s * (Nat.card W : ℝ)^δ := by
    have hp : 1 ≤ (Nat.card T : ℝ) := Nat.one_le_cast.mpr Nat.card_pos
    have hq := Real.rpow_le_rpow_of_exponent_le hp h
    rw [Real.rpow_add (zero_lt_one.trans_le hp)] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr
        (Nat.card_le_card_of_injective _ T.subtype_injective)) hd)
      (Lattice.charge_pos T s).le)
  rw [he, div_le_iff₀ (Lattice.charge_pos _ _)]
  refine ((div_le_iff₀ (Lattice.charge_pos T t)).mp (slice_le A f t T b)).trans ?_
  refine (mul_le_mul_of_nonneg_left hh (phi_nonneg _ _ _)).trans_eq ?_
  ring

namespace Sparse

def logConstant (r : ℕ) (ε : ℝ) : ℝ := Real.exp ε * r.factorial / ε^r

theorem absorb {M ε : ℝ} (hM : 1 ≤ M) (he : 0 < ε) (r : ℕ) :
    (1 + Real.log M)^r ≤ logConstant r ε * M^ε := by
  have h₁ := Real.log_nonneg hM
  have h₂ := Real.pow_div_factorial_le_exp (ε*(1 + Real.log M)) (by positivity) r
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add,
    mul_comm ε (Real.log M), ← Real.rpow_def_of_pos (zero_lt_one.trans_le hM)] at h₂
  rw [logConstant, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).le.trans (h₂.trans_eq (by ring))

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {p : ℕ} [Fact p.Prime]

theorem one_block (h : Widths ι) (a : (ι → ℤ) →+ (κ → ZMod p))
    {s t δ M : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ δ) (ht : t ≤ s + δ)
    (hm : (h.grid.card : ℝ) ≤ M) (r : ℕ) :
    let n := Fintype.card ι
    Widths.loss n r (phi h.grid a s) ≤ Cut.threshold n n *
      (1 + Real.log M)^r * (p : ℝ)^((Fintype.card κ : ℝ)*δ) * phi h.grid a t := by
  intro n
  have hP := one_le_phi h.grid_nonempty a s
  have hQ := (phi_upper h.grid a hs).trans hm
  have hx := Real.log_le_log (zero_lt_one.trans_le hP) hQ
  have hx' := Real.log_nonneg hP
  have hc := phi_change h.grid a hd ht
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg _)] at hc
  have hφ := phi_nonneg h.grid a t
  have hN := zero_le_one.trans (Cut.threshold_one n n)
  unfold Widths.loss Cut.cost
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hc (pow_le_pow_left₀ (by positivity) (add_le_add_right hx 1) _)
      (by positivity) (by positivity)) hN).trans_eq ?_
  ring

end Sparse

end BeyondBox
