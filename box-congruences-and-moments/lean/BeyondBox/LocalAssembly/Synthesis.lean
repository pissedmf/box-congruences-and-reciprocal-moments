module

public import BeyondBox.LocalAssembly.Uniform
public import BeyondBox.LocalAssembly.Observation
public import BeyondBox.LocalAssembly.Matched

/-!
# The localized theorem and joint law, uniform in the block and the real endpoints
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh Real Filter

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ} {η ρ δ ε : ℝ} {s : ℤ}

theorem choose_margin (hl : ∀ i, ρ < α i) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1/16 ∧ (∀ i, ρ + 8*η ≤ α i) ∧ 3*Fintype.card ι*η < ε := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ α univ_nonempty
  let a := (α i - ρ)/8
  let b := ε / (3*(Fintype.card ι:ℝ)+1)
  let η := min a (min (1/32) b)
  have ha : 0 < a := div_pos (sub_pos.mpr (hl i)) (by norm_num)
  have hb : 0 < b := by unfold b; positivity
  have hp : 0 < η := by unfold η; positivity
  have hm : η ≤ a := min_le_left _ _
  have hn : η ≤ min (1/32) b := min_le_right _ _
  refine ⟨η, hp, (hn.trans (min_le_left _ _)).trans_lt (by norm_num), ?_, ?_⟩
  · intro j
    unfold a at hm
    linarith [hi j (mem_univ j)]
  · have ht : η ≤ b := hn.trans (min_le_right _ _)
    unfold b at ht
    rw [le_div_iff₀ (by positivity)] at ht
    linarith

/-- Lines 1761--1783. The integer k is chosen before the outer box.
The common suppression count is k+1. On the full record the error in
total variation is relative to the product of binomial failure shares. -/
theorem records (H : Inputs s) (hs : s ≠ 0) (D : ℝ) (hd : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hη' : η < 1/16)
    (hl : ∀ i, ρ + 8 * η ≤ α i) (hu : ∀ i, α i ≤ 1/2) :
    ∃ k : ℕ, ∀ᶠ L : ℝ in atTop, ∃ X : ℕ,
      ∀ {Q : ℕ} {I : ι → Segment} {M : ι → ℝ}, Sizes Q M α I D → log (scale Q M) = L →
        (∃ q ∈ Ico Q (2*Q), q.Coprime s.natAbs) →
        ∃ z : Setup Q X I M α s D L ρ η, Matched z k δ := by
  obtain ⟨k,h⟩ := uniform H hs D hρ hη hη' hd hl hu
  refine ⟨k, ?_⟩
  filter_upwards [h] with L hL
  obtain ⟨X,hX⟩ := hL
  refine ⟨X, ?_⟩
  intro Q I M hsize he hex
  obtain ⟨z,hz⟩ := hX hsize he
  exact ⟨z,hz.matched hex⟩

/-- Lines 1785--1794. Absolute error over all atoms of the uncapped prime
valuation vectors and all signs. The same outer-volume bound is also available
for both scalar arithmetic weights. -/
theorem joint_law (H : Inputs s) (hs : s ≠ 0) (D : ℝ)
    (hρ : 0 ≤ ρ) (hl : ∀ i, ρ < α i) (hu : ∀ i, α i ≤ 1/2) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {Q : ℕ} {I : ι → Segment} {M : ι → ℝ}, Sizes Q M α I D → log (scale Q M) = L →
      lawError Q I s (primesThrough L ρ) ≤
        c * (Q * realVolume I) * L ^ (-(∑ i, α i) + Fintype.card ι * ρ + ε) ∧
      countError Q I s (mangoldtValue s) ≤
        c * (Q * realVolume I) * L ^ (-(∑ i, α i) + Fintype.card ι * ρ + ε) ∧
      countError Q I s (orderedPrime s) ≤
        c * (Q * realVolume I) * L ^ (-(∑ i, α i) + Fintype.card ι * ρ + ε) := by
  obtain ⟨η,hη,hη',ha,hε⟩ := choose_margin hl he
  obtain ⟨k,h⟩ := uniform H hs D hρ hη hη' (le_refl 0) ha hu
  obtain ⟨c,hc,hc'⟩ := rate_saving s (Nat.succ_pos k) hρ hη (by linarith) ha hu hε
  refine ⟨c,hc, ?_⟩
  filter_upwards [h,hc'] with L hL ht
  obtain ⟨X,hX⟩ := hL
  intro Q I M hsize hlog
  obtain ⟨z,hz⟩ := hX hsize hlog
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) z.volume_pos.le
  have hr := ht _ hp
  refine ⟨hz.joint.trans ((mul_le_mul_of_nonneg_right ?_
    (mul_nonneg hp (rate_mem _ _ _ _ _).1)).trans hr),
    hz.counts.1.trans hr, hz.counts.2.trans hr⟩
  linarith

/-- Lines 1710--1741. A fixed implied constant and a fixed lower threshold
for every modulus block and every admissible choice of real endpoints. -/
theorem labelled_factors (H : Inputs s) (hs : s ≠ 0) (D : ℝ)
    (hl : ∀ i, 0 < α i) (hu : ∀ i, α i ≤ 1/2) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {Q : ℕ} {I : ι → Segment} {M : ι → ℝ}, Sizes Q M α I D → log (scale Q M) = L →
      countError Q I s (mangoldtValue s) ≤
        c * (Q * realVolume I) * L ^ (-(∑ i, α i) + ε) ∧
      countError Q I s (orderedPrime s) ≤
        c * (Q * realVolume I) * L ^ (-(∑ i, α i) + ε) := by
  obtain ⟨c, hc, h⟩ := joint_law H hs D le_rfl hl hu he
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with L ht
  intro Q I M hsize hlog
  simpa only [mul_zero,add_zero] using (ht hsize hlog).2

end BeyondBox.LocalAssembly
