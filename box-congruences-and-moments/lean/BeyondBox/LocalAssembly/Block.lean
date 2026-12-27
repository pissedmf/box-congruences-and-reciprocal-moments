module

public import BeyondBox.LocalAssembly.Costs
public import BeyondBox.LocalAssembly.Geometry
public import BeyondBox.LocalAssembly.Partitions

/-!
# Constructing the joint record comparison for every admissible partition
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.SiftTuples BeyondBox.TupleBudgets Real Filter
open BeyondBox.MarkedThreshold BeyondBox.MarkedComparison

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Q X k d : ℕ} {I : ι → Segment}
  {M α : ι → ℝ} {D L η ρ δ : ℝ} {s : ℤ} {P : ProductInput}

omit [Nonempty ι] in
theorem rate_mem (K : ℕ) (α : ι → ℝ) (ρ η L : ℝ) :
    primaryRate K α ρ η L ∈ Set.Icc (0:ℝ) 1 :=
  failureRate_mem _ _

theorem allowance_mem (hL : 1 ≤ L) (hη : 0 < η) :
    allowance η L ∈ Set.Icc (0:ℝ) 1 :=
  ⟨rpow_nonneg (zero_le_one.trans hL) _, (rpow_le_rpow_of_exponent_le
    hL (show -η/4 ≤ 0 by linarith)).trans_eq (rpow_zero L)⟩

structure Block (z : Setup Q X I M α s D L ρ η) (k : ℕ) (δ : ℝ) : Prop where
  small : Small (Fintype.card ι) s.natAbs D δ η L
  columns : Control Q I s (logPrimes (L^ρ))
    (realVolume I * primaryRate (k+1) α ρ η L * allowance η L)
  powers : (∑ t : State Q I, |μ s t - orderedPrime s t.val|) ≤
    Q * realVolume I * primaryRate (k+1) α ρ η L
  budget : ∀ {γ : Type} (C : Cells Q I (layout X L ρ η α) k γ), Valid C L (partitions δ) →
    Budget (Fintype.card ι) s.natAbs Q (realVolume I) (primaryRate (k+1) α ρ η L)
      (allowance η L) (μ s) (ν s)
      (firstMiss Q I (layout X L ρ η α) (k+1))
      (bothMiss Q I (layout X L ρ η α) (k+1))
      (kernel (z.atlas k C false)) (kernel (z.atlas k C true))

theorem Setup.block (z : Setup Q X I M α s D L ρ η)
    (hc : Costs (Fintype.card ι) s.natAbs Q X (realVolume I)
      (primaryRate (k+1) α ρ η L) D L δ η)
    (hw : WeightScale s (Fintype.card ι) L (LocalAssembly.precision (Fintype.card ι)) η)
    (hm : Estimable P Q I α s L (LocalAssembly.precision (Fintype.card ι)) ρ η)
    (hr : Rounding I L (LocalAssembly.precision (Fintype.card ι)))
    (hp : multiplicityBudget (Fintype.card ι+1) d X * (2 * √(X:ℝ) * log X) ≤ exp (3*L/4))
    (hb : (∑ t ∈ bothMiss Q I (layout X L ρ η α) (k+1), (μ s t + ν s t)) ≤
      exp (3*L/4) + 2 ^ Fintype.card ι * (Q * realVolume I) *
        primaryRate (k+1) α ρ η L * L^(-(η/2)))
    (ha : ∀ γ : Type, MarkedBound γ (layout X L ρ η α) (z.e.cartesian z.h z.hl)
      L k (partitions δ) (rank (Fintype.card ι) D)) : Block z k δ := by
  have hB := (rate_mem (k+1) α ρ η L).1
  have hV := z.volume_pos
  have hZ := allowance_mem z.one z.pos
  let w := z.e.weights z.h z.hl hc.small.overlap d
  have hx : w.powerCost ≤ Q * realVolume I * primaryRate (k+1) α ρ η L * allowance η L := by
    unfold WeightInput.powerCost
    rw [Fintype.card_option]
    exact hp.trans hc.power
  refine ⟨hc.small, z.control hm hr (mul_nonneg (mul_nonneg hV.le hB) hZ.1) hc.control,
    w.powerError.trans (hx.trans (mul_le_of_le_one_right (by positivity) hZ.2)), ?_⟩
  intro γ C hC
  refine ⟨z.h.modulus, hV, hB, hZ.1, hZ.2, μ_nonneg s, ν_nonneg z.h.modulus z.e.hs,
    both_subset _ _ _ _, z.success k C, (fun t => by
      have he : (fun a b : State Q I => Classical.propDecidable (a = b)) =
          (inferInstance : DecidableEq (State Q I)) := Subsingleton.elim _ _
      rw [he]
      exact z.reserve k C t),
    (z.comparison k C (ha γ) hC false).trans hc.marked,
    (z.comparison k C (ha γ) hC true).trans hc.marked,
    hb.trans hc.double, ?_, ?_⟩
  · have hu : (Fintype.card ι:ℝ) + η/3 ≤ LocalAssembly.precision (Fintype.card ι) := by
      unfold LocalAssembly.precision
      linarith [z.small,Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]
    exact (z.first_bound hw hm hr (Nat.succ_pos k) hu).trans hc.first
  · obtain ⟨r, hn, ho, he⟩ := w.overlap (firstMiss Q I (layout X L ρ η α) (k+1))
    exact ⟨r, hn, ho, he.trans hx⟩

end BeyondBox.LocalAssembly
