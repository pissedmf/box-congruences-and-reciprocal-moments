module

public import BeyondBox.SparseSieve.Boundary

/-!
# Persistence of a fixed relative gap at the original rational target
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open MultiplierMoment

variable {q M N : ℕ} {a σ : ℤ} {L s c x y δ ε : ℝ}

/-- All costs in this lemma are measured in units of the common scale H. -/
theorem signed_ratio {B F₀ F₁ A D H : ℝ} (hσ : σ ∈ signs)
    (hs : 0 < s) (hH : 0 < H) (hD : 0 < D) (hδ : 0 < δ)
    (hε : ε ≤ 1) (hsmall : 4*ε ≤ δ)
    (hmain : A ≤ 4*s*H) (hgap : δ*H < (σ:ℝ)*(B-A))
    (hclose : |B-F₀| ≤ ε*H) (hmono : (σ:ℝ)*F₀ ≤ (σ:ℝ)*F₁)
    (hpred : |D-A| ≤ ε*H) :
    δ / (2*(4*s+1)) ≤ (σ:ℝ)*(F₁/D-1) := by
  have hm : D ≤ (4*s+1)*H := by
    linarith [(abs_le.mp hpred).2,mul_le_mul_of_nonneg_right hε hH.le]
  have hl : δ*H/2 ≤ (σ:ℝ)*(F₁-D) := by
    have h₁ := abs_le.mp hclose
    have h₂ := abs_le.mp hpred
    have h₃ := mul_le_mul_of_nonneg_right hsmall hH.le
    rcases sign_cases hσ with rfl|rfl <;> push_cast at hgap hmono ⊢ <;> linarith
  rw [div_sub_one hD.ne',← mul_div_assoc,le_div_iff₀ hD]
  refine le_trans (mul_le_mul_of_nonneg_left hm (by positivity :
    0 ≤ δ / (2*(4*s+1)))) (le_trans ?_ hl)
  exact le_of_eq (by field_simp)

def gap (s δ : ℝ) := δ / (4*(4*s+1))

theorem gap_pos (hs : 0 < s) (hδ : 0 < δ) : 0 < gap s δ := by
  unfold gap
  positivity

theorem transfer (hσ : σ ∈ signs) (hs : 0 < s) (hδ : 0 < δ)
    (he : ε ≤ 1) (he' : 4*ε ≤ δ) (hcost : 392/mag L 2 ≤ gap s δ)
    (ha : IsCoprime a (q:ℤ))
    (hT : Cost ⌊mag L 60⌋₊ (mag L 0.02))
    (hsize : Sizes L M N q (cutoff L s q))
    (hmain : |D q M N (cutoff L s q) - s*mag L 18*(x*y)| ≤ ε*mag L 18)
    (hx : 0 < x) (hx' : x ≤ 2) (hy' : y ≤ 2)
    {B : ℝ} (hgap : δ*mag L 18 < (σ:ℝ)*(B - s*mag L 18*(x*y)))
    (hb : |B - F q a (initial M) (initial N) (initial (cutoff L s q))| ≤ ε*mag L 18) :
    gap s δ ≤ (σ:ℝ)*P q a M N (cutoff L s q) := by
  have hH := mag_pos L 18
  have hpred : s*mag L 18*(x*y) ≤ 4*s*mag L 18 := by
    have hxy : x*y ≤ 4 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hxy (mul_pos hs hH).le]
  have hq := zero_lt_one.trans hsize.modulus
  have hd := D_pos hq (hq.trans_le hsize.volume)
    (Nat.cast_pos.mp ((mag_pos _ _).trans_le hsize.cut))
  have hh := signed_ratio hσ hs hH hd hδ he he' hpred hgap hb
    le_rfl hmain
  have hp := project_grid hsize hT ha (sign_cases hσ)
  refine le_trans ?_ hp
  have h₂ : 2*gap s δ ≤ (σ:ℝ)*E q a M N (cutoff L s q) := by
    unfold E gap
    exact le_trans (le_of_eq (by field_simp; norm_num)) hh
  linarith

end BeyondBox.SparseSieve
