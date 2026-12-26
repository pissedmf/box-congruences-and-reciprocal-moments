module

public import BeyondBox.Mechanism.Series

/-!
# Counting rational centers in a bounded interval
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Multiplicity

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

open Spectrum Correlation

variable {d e w g q v G : ℕ} {B A : ℝ}

abbrev Label := Σ _ : ℕ × ℕ, ℤ

def numerators (q : ℕ) := Icc (-(q:ℤ)) (2*(q:ℤ))

def labels (N : ℕ) (A : ℝ) := (band N A).sigma fun a => numerators (den a)

def center (u : Label) := (u.2:ℝ)/den u.1

theorem numerator_bound (hq : 0 < q) : (numerators q).card ≤ 4*q := by
  rw [numerators,Int.card_Icc]
  omega

theorem labels_bound (hr : 3/4 < r) (hA : 0 ≤ A) (N : ℕ) :
    ((labels N A).card:ℝ) ≤ 4*(W r*A^r) := by
  rw [labels,card_sigma,Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (band_sum hr hA N) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  exact sum_le_sum fun a ha => by exact_mod_cast numerator_bound (band_pos ha).1

theorem enclosed {z : ℤ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h : |x-z/q| ≤ B) (hb : B ≤ 1) (hq : 0 < q) :
    z ∈ numerators q := by
  have he : -1 ≤ (z:ℝ)/q ∧ (z:ℝ)/q ≤ 2 := by
    rw [abs_le] at h
    constructor <;> linarith [hx.1,hx.2]
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)] at he
  rw [numerators,mem_Icc]
  simpa only [neg_one_mul] using (by exact_mod_cast he :
    (-1:ℤ)*q ≤ z ∧ z ≤ 2*q)

theorem label_for (hM : N ≤ M) (hq : 0 < q) (h : 0 < total N q)
    (hg : 0 < g) (hm : 0 < m) (he : q = g^2*m) (hc : cost g m ≤ A)
    {z : ℤ} (hz : z ∈ numerators q) :
    ∃ a ∈ labels (M^2) A, center a = (z:ℝ)/q := by
  have hh := (small_modulus (total_nonempty h)).trans (Nat.pow_le_pow_left hM 2)
  have hl : g ≤ q := Nat.le_of_dvd hq (by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  have hu : m ≤ q := Nat.le_of_dvd hq (by rw [he]; exact dvd_mul_left _ _)
  have hd : den (g,m) = q := he.symm
  exact ⟨⟨(g,m),z⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨seg.mpr ⟨hg,hl.trans hh⟩,seg.mpr ⟨hm,hu.trans hh⟩⟩,hc⟩,by simpa only [hd] using hz⟩,
    by simp only [center,hd]⟩

end Multiplicity

end BeyondBox.Pairs
