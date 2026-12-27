module

public import BeyondBox.MovingDimension.Base
public import BeyondBox.Spectrum.Pairs

/-!
# The difference and product lists with exact normalizations
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs BeyondBox.MovingDimension
open scoped Classical

namespace BeyondBox.MovingObstruction

open scoped Topology

variable {A C : ℝ} {N : ℕ}

abbrev differenceIndices : ℕ → Finset (ℕ × ℕ) := Limit.pairs (fun _ => True)

abbrev productIndices (A C : ℝ) (N : ℕ) : Finset (ℕ × ℕ) :=
  Limit.rect (fun _ => True) N A C

def differenceFrequency (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) ^ 2 - (p.1 : ℤ) ^ 2

def productFrequency (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) * p.2

theorem difference_mono : Monotone differenceIndices := by
  intro M N h i hi
  obtain ⟨hm, hmn, hn⟩ := Spectrum.index_mem.mp hi
  exact Spectrum.index_mem.mpr ⟨hm, hmn, hn.trans h⟩

theorem product_mono (hA : 0 ≤ A) (hC : 0 ≤ C) : Monotone (productIndices A C) := by
  intro M N h
  rintro ⟨u, v⟩ huv
  obtain ⟨⟨hu, h₁⟩, ⟨hv, h₂⟩, _⟩ := Limit.mem_rect.mp huv
  refine Limit.mem_rect.mpr ⟨⟨hu, h₁.trans ?_⟩, ⟨hv, h₂.trans ?_⟩, trivial⟩
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hA)
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hC)

theorem difference_card (N : ℕ) :
    ((differenceIndices N).card : ℝ) = ((N : ℝ) ^ 2 - N) / 2 :=
  Spectrum.P_eq N

theorem product_card (A C : ℝ) (N : ℕ) :
    (productIndices A C N).card = ⌊A * N⌋₊ * ⌊C * N⌋₊ := by
  simp [productIndices, Limit.rect, Size.segment_card]

theorem difference_growth : Growth differenceIndices (1 / 2) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hn := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).div_const (2 : ℝ)
  rw [sub_zero] at hn
  refine hn.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [difference_card]
  field_simp

theorem product_growth (hA : 0 ≤ A) (hC : 0 ≤ C) : Growth (productIndices A C) (A * C) := by
  have hf (a : ℝ) (ha : 0 ≤ a) : Tendsto (fun N : ℕ => (⌊a * N⌋₊ : ℝ) / N) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  refine ((hf A hA).mul (hf C hC)).congr' ?_
  filter_upwards with N
  rw [product_card, Nat.cast_mul, div_mul_div_comm, sq]

theorem difference_bound : ∀ i ∈ differenceIndices N,
    |(differenceFrequency i : ℝ)| ≤ 1 * (N : ℝ) ^ 2 := by
  intro i hi
  obtain ⟨_, hmn, hn⟩ := Spectrum.index_mem.mp hi
  unfold differenceFrequency
  push_cast
  have hm : (i.1 : ℝ) ^ 2 ≤ (i.2 : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hmn.le 2
  have hb : (i.2 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hn 2
  rw [abs_of_nonneg (sub_nonneg.mpr hm), one_mul]
  exact sub_le_self _ (sq_nonneg _) |>.trans hb

theorem product_bound (hA : 0 ≤ A) (hC : 0 ≤ C) : ∀ i ∈ productIndices A C N,
    |(productFrequency i : ℝ)| ≤ (A * C) * (N : ℝ) ^ 2 := by
  rintro ⟨u, v⟩ hi
  obtain ⟨⟨_, hu⟩, ⟨_, hv⟩, _⟩ := Limit.mem_rect.mp hi
  have hu' := (Nat.cast_le (α := ℝ) |>.mpr hu).trans (Nat.floor_le (by positivity))
  have hv' := (Nat.cast_le (α := ℝ) |>.mpr hv).trans (Nat.floor_le (by positivity))
  simp only [productFrequency, Int.cast_mul, Int.cast_natCast]
  rw [abs_of_nonneg (by positivity), sq, mul_mul_mul_comm A C]
  exact mul_le_mul hu' hv' (by positivity) (by positivity)

end BeyondBox.MovingObstruction
