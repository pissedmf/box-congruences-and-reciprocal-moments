module

public import BeyondBox.SparseSieve.Obstruction

/-!
# Prescribed powers and the original rational target
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter MultiplierMoment BeyondBox.Pairs.Limit BeyondBox.Pairs.PrimeBins
open scoped Topology

variable {N : ℕ} {α s c₁ x y : ℝ} {j σ : ℤ} {r b : ℚ} {v : Point}

/-- The centered pair count in the powers of N used in C04. -/
def statistic (α s : ℝ) (N : ℕ) : ℝ :=
  ((pairs (symmetricHit α (s*(N:ℝ)^(-(11/10):ℝ))) N).card:ℝ)

def PairAsymptotic (α s : ℝ) :=
  Tendsto (fun N : ℕ => statistic α s N / (s*(N:ℝ)^(9/10:ℝ))) atTop (𝓝 1)

theorem threshold_eq (hN : 0 < N) (s : ℝ) :
    threshold (base N) s = s*(N:ℝ)^(-(11/10):ℝ) := by
  rw [threshold,mag_base hN,show (22:ℝ)/20=11/10 by norm_num,
    rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]

theorem pair_asymptotic_iff (hs : 0 < s) : PairAsymptotic α s ↔ PairLaw α s := by
  have he : ∀ᶠ N : ℕ in atTop,
      statistic α s N / (s*(N:ℝ)^(9/10:ℝ)) * s =
        ((pairs (symmetricHit α (threshold (base N) s)) N).card:ℝ) / mag (base N) 18 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    rw [statistic,threshold_eq hN,mag_base hN,show (18:ℝ)/20=9/10 by norm_num,
      mul_comm s ((N:ℝ)^(9/10:ℝ)),← div_div,div_mul_cancel₀ _ hs.ne']
  constructor
  · intro h
    unfold PairAsymptotic at h
    have hh := h.mul_const s
    rw [one_mul] at hh
    exact hh.congr' he
  · intro h
    unfold PairLaw at h
    have hh := h.div_const s
    rw [div_self hs.ne'] at hh
    refine hh.congr' ?_
    filter_upwards [he] with N hN
    rw [← hN,mul_div_cancel_right₀ _ hs.ne']

def targetN (N : ℕ) (c : ℝ) (q : ℕ) := ⌊c*q*(N:ℝ)^(-(11/10):ℝ)⌋₊

theorem targetN_eq (hN : 0 < N) (c : ℝ) (q : ℕ) :
    targetN N c q = cutoff (base N) c q := by
  rw [targetN,cutoff,threshold_eq hN,mul_right_comm]

theorem ForcedAt.original (h : ForcedAt (base N) s c₁ x y j σ r b v)
    (hN : 0 < N) :
    let Q := form r.den b.den v
    let A := numer r.num b.num v
    c₁ ≤ (σ:ℝ)*P Q (j*A) ⌊x*N⌋₊ ⌊y*N⌋₊ (targetN N s Q) := by
  simpa only [width,size_eq hN,targetN_eq hN] using h.2.2.2

end BeyondBox.SparseSieve
