module

public import BeyondBox.Gauge.Dimension

/-!
# Simultaneous power laws on the family of offsets of prime squares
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

open Correlation Cantor

theorem addresses_null (F : Cantor.Family) {E : Set ℝ} (h : dimH E < ENNReal.ofReal (Cantor.exponent F.d)) :
    volume (F.addresses E) = 0 := by
  by_contra hn
  obtain ⟨s,_,hs,ht⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hp := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hs)
  exact hs.not_ge (F.mass_dimension hp
    ((ENNReal.ofReal_lt_ofReal_iff (exponent_pos F.degree)).mp ht) hn)

theorem transfer (F : Cantor.Family) (ht : 0 < t) (ht' : t < 2) (hd : dim t < Cantor.exponent F.d) :
    ∀ᵐ x ∂volume, x ∈ unit → Uniform (F.value x) t := by
  have ha := addresses_null F ((upper_dimension ht ht').trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (exponent_pos F.degree)).mpr hd))
  have hh : ∀ᵐ x ∂volume, x ∉ F.addresses (exceptional t) := by
    rw [ae_iff]
    simpa using ha
  filter_upwards [hh,F.members] with x hx hv hu
  exact Classical.byContradiction fun hn => hx ⟨hu,⟨(hv hu).1.1.le,(hv hu).1.2⟩,hn⟩

def BelowSixFifths (x : ℝ) := ∀ s : ℝ, 0 < s → s < 6/5 → Uniform x s

theorem all_scales (F : Cantor.Family) (hf : F.d = 2) :
    ∀ᵐ x ∂volume, x ∈ unit → BelowSixFifths (F.value x) := by
  have he (q : ℚ) : ∀ᵐ x ∂volume, x ∈ unit → (0:ℝ) < q → (q:ℝ) < 6/5 → Uniform (F.value x) q := by
    by_cases h : (0:ℝ) < q ∧ (q:ℝ) < 6/5
    · have hh : dim q < Cantor.exponent F.d := by
        rw [hf,dim,Cantor.exponent,div_lt_div_iff₀ (by linarith [h.1]) (by positivity)]
        push_cast
        linarith [h.2]
      filter_upwards [transfer F h.1 (by linarith [h.2]) hh] with x hx hu _ _
      exact hx hu
    exact Eventually.of_forall fun _ _ ha hb => False.elim (h ⟨ha,hb⟩)
  filter_upwards [ae_all_iff.mpr he] with x hx hu t ht hl
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
  exact (hx q hu (ht.trans hq) hq').mono hq.le

theorem full_scales :
    dimH {x ∈ coefficients 2 | BelowSixFifths x} = 3/4 := by
  let F : Cantor.Family := ⟨2,le_rfl⟩
  have he : ENNReal.ofReal (Cantor.exponent F.d) = 3/4 := by
    norm_num [F,Cantor.exponent,ENNReal.ofReal_div_of_pos]
  rw [← he]
  refine F.full_dimension (fun _ hx => hx.1) ?_
  filter_upwards [F.members,all_scales F rfl] with x hx hs hu
  exact ⟨hx hu,hs hu⟩

end Spectrum

end BeyondBox.Pairs
