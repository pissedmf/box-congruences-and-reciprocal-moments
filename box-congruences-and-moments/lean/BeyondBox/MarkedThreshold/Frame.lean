module

public import BeyondBox.MarkedThreshold.Threshold

/-!
# Uniform geometric bounds on all shifted windows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

def divisions (u : ℝ) := ⌈log u / log 2⌉₊

theorem covered {u : ℝ} (hu : 0 < u) : u ≤ (2:ℝ)^divisions u := by
  have h := Nat.le_ceil (log u / log 2)
  rw [div_le_iff₀ (by linarith [half_log_two] : (0:ℝ) < log 2)] at h
  rw [← log_le_log_iff hu (by positivity),log_pow]
  exact h

theorem divisions_le {u : ℝ} (hu : 1 ≤ u) : (divisions u : ℝ) ≤ 2 * log u + 1 := by
  have h := log_nonneg hu
  have hl : 0 < log 2 := by linarith [half_log_two]
  refine (Nat.ceil_lt_add_one (div_nonneg h hl.le)).le.trans (add_le_add ?_ le_rfl)
  rw [div_le_iff₀ hl]
  nlinarith [mul_le_mul_of_nonneg_left half_log_two h]

variable {α : Type*} [Fintype α] [DecidableEq α] {s : ℤ} {X d p : ℕ}
    {D : Layout α} {J : Option α → Finset ℕ} {V : Ambient J s X}
    {θ κ T : ℝ} {H : PrimeOffer s θ κ (2*p+2)} {B : ProgressionOffer (p+6)}

/-- T is a small fixed power of the outer logarithm. The layout contains
all four residue classes, both sets of ranges and the modulus coordinate. -/
structure Frame (D : Layout α) (V : Ambient J s X) (θ κ T : ℝ) (d : ℕ) : Prop where
  hX : 2 ≤ X
  hY : D.Y = X
  hcap : D.cap ≤ 4 * (d:ℝ) * log T
  log_lower : T ≤ log X
  log_upper : 1 + log X ≤ T^d
  band_lower : ∀ u, T^4 ≤ D.lower u
  band_upper : ∀ u, T * D.upper u ≤ log X
  window : ∀ x ∈ starts V.origin V.windows, T ≤ log x ∧ log x ≤ T^d ∧
    16 * T ≤ (log x)^κ ∧ T ≤ (log x)^(1-κ) ∧ (log x)^θ ≤ log X ∧
    ∀ u, D.upper u ≤ (log x)^θ

namespace Frame

variable (G : Frame D V θ κ T d) (h : Ready H B (Fintype.card α) d T)

include G h in
theorem w_le : cutoffSize T (power H d) ≤ X := by
  have hp : 0 < (cutoffSize T (power H d):ℝ) := h.pos.trans_le h.width_lower
  have hx : 0 < X := by have := G.hX; omega
  exact_mod_cast (log_le_log_iff hp (by exact_mod_cast hx : (0:ℝ) < X)).mp
    ((cutoffSize_log h.two h.width).trans G.log_lower)

omit [DecidableEq α] in
include h in
theorem shift_le : s.natAbs ≤ cutoffSize T (power H d) :=
  by exact_mod_cast h.shift.trans h.width_lower

def location : Layout.Location D X (H.k+1) (cutoffSize T (power H d)) where
  divisions := MarkedThreshold.divisions X
  hX := by have := G.hX; omega
  hY := by
    have hx : 0 < X := by have := G.hX; omega
    rw [G.hY]
    exact_mod_cast covered (by exact_mod_cast hx : (0:ℝ) < X)
  above := fun u => (cutoffSize_log h.two h.width).trans
    ((le_self_pow₀ h.one (by norm_num : 4 ≠ 0)).trans (G.band_lower u))
  logWidth := by
    intro u
    by_cases he : 0 ≤ D.upper u
    · exact (mul_le_mul_of_nonneg_right h.k he).trans (G.band_upper u)
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge he)).trans
        (log_natCast_nonneg X)

include G h in
theorem tag_bound :
    ((8 * Fintype.card α * D.cap ^ (H.k+1) : ℕ) : ℝ) ≤ T := by
  push_cast
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) G.hcap (H.k+1)) (by positivity)).trans h.tags

end Frame

end BeyondBox.MarkedThreshold
