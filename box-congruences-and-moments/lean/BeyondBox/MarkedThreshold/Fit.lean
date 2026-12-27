module

public import BeyondBox.MarkedThreshold.WindowScale
public import BeyondBox.MarkedThreshold.Specialize

/-!
# Geometric hypotheses at the scale of the outer box
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

variable {α : Type*} [Fintype α] [DecidableEq α] {s : ℤ} {X d p : ℕ}
    {D : Layout α} {J : Option α → Finset ℕ} {V : Ambient J s X}
    {θ κ T : ℝ} {H : PrimeOffer s θ κ (2*p+2)} {B : ProgressionOffer (p+6)}

variable {L η : ℝ}

/-- The logarithms of X and all starts may vary by fixed factors when
compared to the logarithm L of the original outer product. -/
structure Comparable (V : Ambient J s X) (L : ℝ) : Prop where
  hX : 2 ≤ X
  lower : L/2 ≤ log X
  upper : log X ≤ 2*L
  windows : ∀ x ∈ starts V.origin V.windows, L/2 ≤ log x ∧ log x ≤ 2*L

theorem fit (h : WindowScale L η T d) (hv : Comparable V L)
    (hY : D.Y = X) (hc : D.cap = divisions L)
    (hl : ∀ u, L^η ≤ D.lower u) (hu : ∀ u, D.upper u ≤ L^(1/2-η)) :
    Frame D V (1/2-η/2) (η/4) T d where
  hX := hv.hX
  hY := hY
  hcap := by rw [hc]; exact h.cap
  log_lower := (h.window hv.lower hv.upper).1
  log_upper := by linarith [hv.upper,h.wide]
  band_lower := fun u => h.small.trans (hl u)
  band_upper := by
    intro u
    refine (mul_le_mul_of_nonneg_left (hu u) h.pos.le).trans (h.lower.trans ?_)
    linarith [h.ceiling.1,h.ceiling.2,hv.lower,h.ht]
  window := by
    intro x hx
    obtain ⟨ha,hb⟩ := hv.windows x hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.window ha hb
    exact ⟨h₁,h₂,h₃,h₄,h₅.trans hv.lower,fun u => (hu u).trans h₆⟩

/-- The exponent z is fixed independently of the number of marked primes.
f controls the number of cells and r is the desired saving exponent. -/
def loss (α : Type*) [Fintype α] (d f : ℕ) :=
  d * ((Fintype.card (Option α) + 1)^2) + d*f + d + 1

def precision (α : Type*) [Fintype α] (d f r : ℕ) :=
  loss α d f * 6 + d*r

namespace Frame

variable (G : Frame D V θ κ T d) (h : Ready H B (Fintype.card α) d T)

include G h in
theorem log_budget (f : ℕ) : 64 * (1 + log X) ≤ T^loss α d f := by
  have hp := h.pos
  calc
    _ ≤ T * T^d := mul_le_mul (by linarith [h.large]) G.log_upper
      (add_nonneg zero_le_one (log_natCast_nonneg _)) hp.le
    _ = T^(d+1) := (pow_succ' T d).symm
    _ ≤ _ := pow_le_pow_right₀ h.one (by unfold loss; omega)

include G h in
theorem harmonic_budget (f : ℕ) :
    (1 + log X)^((Fintype.card (Option α) + 1)^2) ≤ T^loss α d f := by
  refine (pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg _)) G.log_upper _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ h.one (by unfold loss; omega)

omit [DecidableEq α] in
include h in
theorem cell_budget (f : ℕ) (hl : 0 ≤ L) (hu : L ≤ T^d) :
    L^f ≤ T^loss α d f := by
  refine (pow_le_pow_left₀ hl hu f).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ h.one (by unfold loss; omega)

omit [DecidableEq α] in
include h in
theorem saving_budget {r f : ℕ} (he : p = precision α d f r) (hl : 0 ≤ L) (hu : L ≤ T^d) :
    (T^loss α d f)^6 * L^r ≤ T^p := by
  rw [he,precision,pow_add,pow_mul,pow_mul]
  have hp := h.pos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu r) (by positivity)

end Frame

end BeyondBox.MarkedThreshold
