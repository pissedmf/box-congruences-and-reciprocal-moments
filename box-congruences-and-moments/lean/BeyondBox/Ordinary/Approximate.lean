module

public import BeyondBox.Ordinary.Tests

/-!
# Uniform step approximation including a possible atom at zero
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

variable {f : ℝ → ℝ}

theorem partition (hc : Centered x 1) (hl : Light x)
    (hL : 0 < L) (hf : Continuous f) (he : 0 < ε) :
    ∃ g, rule x L g ∧ (∀ y ∈ Set.Icc (0:ℝ) L, |f y - g y| ≤ ε) ∧
      ∀ y, L < y → g y = 0 := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Set.Icc (0:ℝ) L) hf.continuousOn) ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (L/δ)
  have hp := (div_pos hL hδ).trans hn
  let d := L/n
  have hd : 0 < d := div_pos hL hp
  have hd' : d < δ := (div_lt_iff₀ hp).mpr (((div_lt_iff₀ hδ).mp hn).trans_eq (mul_comm ..))
  have he' : (n:ℝ)*d = L := mul_div_cancel₀ _ hp.ne'
  have hi (i : ℕ) (hi : i ≤ n) :
      ∃ g, rule x L g ∧ (∀ y ∈ Set.Icc (0:ℝ) (i*d), |f y - g y| ≤ ε) ∧
        ∀ y, (i:ℝ)*d < y → g y = 0 := by
    induction i with
    | zero =>
      refine ⟨chunk 0 (f 0),chunk_rule hc hl le_rfl hL.le _,?_,?_⟩
      · intro y hy
        have : y = 0 := by simpa [Set.Icc_self] using hy
        simpa [this,chunk] using he.le
      intro y hy
      simp [chunk,not_le.mpr (by simpa using hy : 0 < y)]
    | succ i ih =>
      obtain ⟨g,hg,ha,hb⟩ := ih (by omega)
      let a := (i:ℝ)*d
      let b := ((i+1:ℕ):ℝ)*d
      have ha' : 0 ≤ a := by unfold a; positivity
      have heq : b = a+d := by unfold a b; push_cast; ring
      have hab : a < b := by linarith
      have hb' : b ≤ L := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hi) hd.le).trans_eq he'
      refine ⟨_,hg.add ((chunk_rule hc hl (ha'.trans hab.le) hb' (f b)).sub
        (chunk_rule hc hl ha' (hab.le.trans hb') (f b))),?_,?_⟩
      · intro y hy
        have hy' : y ≤ b := hy.2
        by_cases h : y ≤ a
        · simpa [chunk,h,hy'] using ha y ⟨hy.1,h⟩
        have h₁ := hb y (lt_of_not_ge h)
        have h₂ := hu y ⟨hy.1,hy'.trans hb'⟩ b ⟨ha'.trans hab.le,hb'⟩
          (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
        simpa [h₁,chunk,h,hy',Real.dist_eq] using h₂.le
      intro y hy
      have h : b < y := hy
      simp [chunk,hb y (hab.trans h),not_le.mpr h,not_le.mpr (hab.trans h)]
  simpa only [he'] using hi n le_rfl

end Spectrum

end BeyondBox.Pairs
