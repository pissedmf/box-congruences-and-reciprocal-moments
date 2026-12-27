module

public import BeyondBox.LocalTitchmarsh.Normalise
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-!
# Explicit leading terms and relative errors for the two laws
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {μ ν : α → ℝ} {F D : Finset α} {K : α → β → ℝ} {J : α → γ → ℝ}
    {B T P z C : ℝ}

/-- Take P = QV, T = VΣ_Q and z a constant times the relative error L^(-η/4).
All five small costs are bounded on the same scale P B z. -/
theorem scaled_comparison
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a) (hD : D ⊆ F)
    (hK : Success K F) (hJ : ∀ a, ∑ b, J a b = if a ∈ F \ D then 1 else 0)
    (hP : 0 ≤ P) (hB : 0 ≤ B) (hz : 0 ≤ z) (hz' : z ≤ 1) (hT : T ≤ C * P)
    (hp : recordNorm K μ ν ≤ P * B * z)
    (hr : recordNorm J μ ν ≤ P * B * z)
    (he : ∑ a ∈ D, (μ a + ν a) ≤ P * B * z)
    (hm : |(∑ a ∈ F, ν a) - B * T| ≤ P * B * z)
    (r : α → ℝ) (hr0 : ∀ a, 0 ≤ r a)
    (ho : ∀ a ∈ F, ν a ≤ z * μ a ∨ μ a ≤ r a)
    (ht : ∑ a ∈ F, r a ≤ P * B * z) :
    |(∑ a, μ a) - (∑ a, ν a)| ≤ 3 * (P * B * z) ∧
    |recordNorm (fullRecord K F) μ ν - 2 * (B * T)| ≤ (13 + 2 * C) * (P * B * z) := by
  obtain ⟨ha, hd⟩ := joint_from_ratio hμ hν hD hK hp hJ hr he hm hz r hr0 ho ht
  have hb := mul_le_mul_of_nonneg_left hT hB
  have hzz := mul_le_of_le_one_right (mul_nonneg hP hB) hz'
  have hl : z * (B * T + P * B * z + (P * B * z + P * B * z)) ≤ (C + 3) * (P * B * z) := by
    calc
      _ ≤ z * (B * (C * P) + P * B + (P * B + P * B)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb hzz) (add_le_add hzz hzz)) hz
      _ = _ := by ring
  constructor
  · linarith only [ha]
  · linarith only [hd, hl]

/-- The admissible case. The lower bound P ≤ C T and a quantitative smallness
condition ensure both denominators are positive. -/
theorem scaled_probability
    (hμ : ∀ a, 0 ≤ μ a) (hK : Success K F)
    (hP : 0 < P) (hB : 0 ≤ B) (hB' : B ≤ 1) (hz : 0 ≤ z)
    (hC : 0 < C) (hs : 8 * C * z ≤ 1) (hT : P ≤ C * T)
    (htotal : |(∑ a, ν a) - T| ≤ P * z)
    (hmass : |(∑ a, μ a) - (∑ a, ν a)| ≤ 3 * (P * B * z))
    (hnorm : |recordNorm (fullRecord K F) μ ν - 2 * (B * T)| ≤
      (13 + 2 * C) * (P * B * z)) :
    0 < (∑ a, μ a) ∧ 0 < (∑ a, ν a) ∧
    |lawTV (fullRecord K F) μ ν - B| ≤ (18 + 2 * C) * C * B * z := by
  have ht : P / C ≤ T := (div_le_iff₀ hC).mpr (by rwa [mul_comm])
  have htn : 0 < T := (div_pos hP hC).trans_le ht
  have hsmall : 8 * P * z ≤ T := by
    calc
      _ ≤ 8 * (C * T) * z := by gcongr
      _ = T * (8 * C * z) := by ring
      _ ≤ T := mul_le_of_le_one_right htn.le hs
  have hb : P * B * z ≤ P * z := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hP.le hB') hz
  have hv : T ≤ 2 * ∑ a, ν a := by linarith only [hsmall, (abs_le.mp htotal).1, htn]
  have hn : 0 < ∑ a, ν a := by linarith only [hv, htn]
  have hm : 0 < ∑ a, μ a := by
    linarith only [hsmall, hb, htn, hv, (abs_le.mp hmass).1]
  refine ⟨hm, hn, (lawTV_error hK hμ hm hn hB hmass hnorm htotal).trans ?_⟩
  rw [div_le_iff₀ (mul_pos zero_lt_two hn)]
  have hle := hT.trans (mul_le_mul_of_nonneg_left hv hC.le)
  calc
    _ = (18 + 2 * C) * B * z * P := by ring
    _ ≤ (18 + 2 * C) * B * z * (C * (2 * ∑ a, ν a)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by ring

/-- The unnormalised norm suffices for counting, including nonadmissible blocks. -/
theorem scaled_norm (hP : 0 ≤ P) (hB : 0 ≤ B) (hz : z ≤ 1)
    (hC : 0 ≤ C) (hT : T ≤ C * P)
    (hnorm : |recordNorm (fullRecord K F) μ ν - 2 * (B * T)| ≤
      (13 + 2 * C) * (P * B * z)) :
    recordNorm (fullRecord K F) μ ν ≤ (13 + 4 * C) * (P * B) := by
  have hs := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg hP hB) hz)
    (show 0 ≤ 13 + 2 * C by positivity)
  linarith only [(abs_le.mp hnorm).2, hs, mul_le_mul_of_nonneg_left hT hB]

end BeyondBox.LocalTitchmarsh
