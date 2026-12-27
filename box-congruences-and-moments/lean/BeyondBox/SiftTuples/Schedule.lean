module

public import BeyondBox.SiftTuples.Growth
public import BeyondBox.SiftTuples.MertensLog
public import BeyondBox.SiftTuples.Scales

/-!
# Choice of the coordinate parameters uniformly in the subinterval
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Real Filter

/-- In the application m = log M, u = log Y, and F can be any fixed
constant above the outer interval loss. The bound is uniform in a and b. -/
structure IntervalScale (L F η m u H : ℝ) (a b C : ℕ) : Prop where
  cutoff : 1 ≤ u
  moderate : u ≤ L
  separation : u * L^η ≤ m
  left : 0 < a
  lower : m - 1 ≤ log a
  order : a ≤ b
  cap : b ≤ C
  length : 0 < H
  full : m - F * log L ≤ log H
  short : log b ≤ log H + F * log L

variable {L F A η m u H : ℝ} {a b C : ℕ}

namespace IntervalScale

variable (h : IntervalScale L F η m u H a b C) (g : Growth L F A η)

include h g

theorem gap : L ^ η ≤ m := by
  have hp : 0 < L := (exp_pos _).trans_le g.large
  exact (le_mul_of_one_le_left (Real.rpow_nonneg hp.le η) h.cutoff).trans h.separation

theorem tests : (sieveOrder L A : ℝ) * u ≤ m / 12 := by
  have hu : 0 ≤ u := zero_le_one.trans h.cutoff
  linarith [mul_le_mul_of_nonneg_right g.order hu, h.separation]

theorem range :
    quotientRange (logPrimes u) a (logCut (m/3)) (logCut (m/8)) (sieveOrder L A) := by
  have hu : 0 ≤ u := zero_le_one.trans h.cutoff
  have hm := g.root_sq.trans (h.gap g)
  have hp : (0:ℝ) < a := by exact_mod_cast h.left
  refine quotientRange_of_max (logPrimes_max u) (Nat.floor_pos.mpr (one_le_exp hu)) ?_
  have hd := (logCut_bounds (show 0 ≤ m/3 by linarith)).2
  have ht := (logCut_bounds (show 0 ≤ m/8 by linarith)).2
  have h₀ : log (logCut (m/8)) + (log (logCut (m/3)) + sieveOrder L A * u) ≤ log a := by
    linarith [h.lower,h.tests g]
  have h₁ := (le_log_iff_exp_le hp).mp h₀
  rw [exp_add, exp_add, exp_log (by exact_mod_cast logCut_pos (m/8) : (0:ℝ)<logCut (m/8)),
    exp_log (by exact_mod_cast logCut_pos (m/3) : (0:ℝ)<logCut (m/3)), exp_natCast_mul] at h₁
  have h₂ := pow_le_pow_left₀ (by positivity) (Nat.floor_le (exp_pos u).le) (sieveOrder L A)
  exact_mod_cast (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ logCut (m/3)))
    (by positivity : (0:ℝ) ≤ logCut (m/8))).trans h₁

theorem budget (hr : reciprocalMass (logPrimes u) ≤ 2 * log L) :
    LogBudget (logPrimes u) b (logCut (m/3)) (sieveOrder L A)
      (L ^ (-(A+6+F))) (log (3/2) / u) H L A := by
  have hp : 0 < L := (exp_pos _).trans_le g.large
  have hu : 0 < u := zero_lt_one.trans_le h.cutoff
  have hm := g.root_sq.trans (h.gap g)
  have hd := logCut_bounds (show 0 ≤ m/3 by linarith)
  refine budget_of_growth (F := F) hr ?_ h.short ?_ ?_ ?_
  · have hj := mul_le_mul_of_nonneg_left (logPrimes_card h.cutoff)
      (by positivity : 0 ≤ (sieveOrder L A:ℝ))
    linarith [h.full,g.length,h.gap g,h.tests g]
  · rw [Real.log_rpow hp]
    norm_num
  · have hx := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp
      (Nat.le_ceil ((A+8)*log L/log 2))
    unfold sieveOrder
    linarith
  · have ht : u * L^η / 3 ≤ log (logCut (m/3)) := by linarith [h.separation]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht
      (div_nonneg (log_pos (by norm_num : (1:ℝ)<3/2)).le hu.le))
    refine le_trans ?_ (le_of_eq (show log (3/2) / 3 * L^η =
      log (3/2) / u * (u * L^η / 3) by field_simp))
    linarith [g.rankin]

end IntervalScale

/-- Uniform existence of the local sieve data for any prescribed logarithmic loss.
These are the precise scalar hypotheses of the tensor comparison. -/
theorem coordinate_eventually (hs : HumphriesInput) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hη : 0 < η) {c R : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ {m u H : ℝ} {a b C : ℕ},
      IntervalScale L F η m u H a b C → R/u ≤ c/2 → MertensAt (logPrimes u) c R u →
      ∃ d : CoordinateData (logPrimes u) a b C,
        0 < d.δ ∧ LogBudget (logPrimes u) b d.D d.j d.δ d.s H L A := by
  filter_upwards [growth_eventually F hA hη, eventually_ge_atTop (2/c),
    liouville_uniform hs (by positivity : 0 < A+6+F) hη] with L g hl hlio
  intro m u H a b C h hr hm
  have hp : 0 < L := (exp_pos _).trans_le g.large
  have hu : 0 < u := zero_lt_one.trans_le h.cutoff
  have hσ : 0 ≤ log (3/2) / u := div_nonneg (log_pos (by norm_num)).le hu.le
  have he := h.range g
  have hd : logCut (m/3) ≤ C := by
    have ht := he ∅ (mem_powerset.mpr (empty_subset _)) (by simp)
    rw [prod_empty,mul_one] at ht
    exact (((Nat.le_mul_of_pos_left _ (logCut_pos (m/8))).trans ht).trans h.order).trans h.cap
  have hq (p : ℕ) (hh : p ∈ logPrimes u) : (p:ℝ)^(log (3/2)/u) ≤ 3/2 := by
    obtain ⟨h₀,h₁⟩ := logPrimes_mem.mp hh
    rw [Real.rpow_def_of_pos (by exact_mod_cast h₀.pos : (0:ℝ)<p),
      ← Real.le_log_iff_exp_le (by norm_num)]
    exact (mul_le_mul_of_nonneg_right h₁ hσ).trans_eq (mul_div_cancel₀ _ hu.ne')
  exact ⟨⟨_,_,_,_,_,logCut_pos _,hd.trans_lt C.lt_two_pow_self,h.cap,
      Real.rpow_nonneg hp.le _,hlio _ (g.quotient_log (h.gap g)),he,hσ,hq⟩,
    Real.rpow_pos_of_pos hp _,h.budget g (reciprocal_log hu hc hr hm h.moderate hl)⟩

end BeyondBox.SiftTuples
