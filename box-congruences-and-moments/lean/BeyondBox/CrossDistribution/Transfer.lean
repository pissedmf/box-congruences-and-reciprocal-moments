module

public import BeyondBox.CrossDistribution.Loss

/-!
# A uniform quadratic discrepancy bound outside the rational obstruction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossDistribution

private theorem transfer (et : ErdosTuran) (weyl : Weyl) :
    ∃ T : ℝ, ∀ {t N ξ : ℝ}, T ≤ t → Sizes t N → Avoid t N ξ → ∀ δ b : ℝ,
      0 ≤ b → b ≤ 1 →
      |(∑ z ∈ block N, if Int.fract (ξ*(z:ℝ)^2 + δ) < b then (1:ℝ) else 0) -
        ((block N).card:ℝ)*b| ≤ 120 * N / t^16 := by
  obtain ⟨E,_,he⟩ := et
  obtain ⟨C,_,hc⟩ := weyl (1/1000) (by norm_num)
  refine ⟨max E C,?_⟩
  intro t N ξ ht h ha δ b hb hb'
  let f (z : ℕ) := ξ*(z:ℝ)^2 + δ
  have hlen : ⌈N⌉₊ < ⌈2*N⌉₊ := by
    have h' := h.length
    rw [block,Nat.card_Ico] at h'
    omega
  let F (k : ℕ) := ‖expo (block N) (fun z => k * f z)‖
  have hw (k) (hk : k ∈ Icc 1 ⌊t^18⌋₊) : F k ≤ 3 * ((block N).card:ℝ) / t^18 := by
    obtain ⟨q,hq,hlo,hhi⟩ := approximate h ha hk
    have hh := hc _ _ hlen (k*ξ) 0 (k*δ) q hq
    apply weyl_loss h hlo hhi (max_le_iff.mp ht).2
    simpa only [F, block, f, mul_add, mul_assoc, zero_mul, add_zero] using hh
  exact et_loss h (max_le_iff.mp ht).1 F hw (fun _ => norm_nonneg _)
    (he _ h.length f b hb hb' _ h.cutoff)

/-- The normalized length L is allowed to exceed one. The full integer periods
and the possible one-point rounding of the outer interval are both counted. -/
theorem quadratic (et : ErdosTuran) (weyl : Weyl) :
    ∃ T : ℝ, ∀ {t N ξ : ℝ}, T ≤ t → Sizes t N → Avoid t N ξ → ∀ δ L : ℝ,
      0 ≤ L → L ≤ t →
      |(∑ z ∈ block N, ((slice L (ξ*(z:ℝ)^2 + δ)).card:ℝ)) - N*L| ≤ N/t^14 := by
  obtain ⟨T,hT⟩ := transfer et weyl
  refine ⟨T,?_⟩
  intro t N ξ ht h ha δ L hL hLt
  have hp := h.pos
  have hn : 0 < N := by linarith [h.two]
  have hm : t ≤ N / t^16 := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact (pow_le_pow_right₀ h.start (by decide : 17 ≤ 200)).trans h.low
  have he : |((block N).card:ℝ)*L - N*L| ≤ N / t^16 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hL]
    exact (mul_le_of_le_one_left hL (block_size hn.le)).trans (hLt.trans hm)
  have hd := slices hL (block N) (fun z => ξ*(z:ℝ)^2 + δ) (hT ht h ha δ)
  refine (abs_sub_le _ (((block N).card:ℝ)*L) _).trans ((add_le_add hd he).trans ?_)
  calc
    _ = 241 * N / t^16 := by ring
    _ ≤ t^2 * N / t^16 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith [h.large]) hn.le
    _ = _ := by field_simp

end BeyondBox.CrossDistribution
