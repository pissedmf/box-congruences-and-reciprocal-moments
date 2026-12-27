module

public import BeyondBox.TupleBudgets.Model
public import BeyondBox.TupleBudgets.Fair

/-!
# Per-modulus errors measured against the full outer volume
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

open scoped Function

variable {ι : Type*} [Fintype ι] [Nonempty ι] {P : ProductInput} {H : ι → ℝ}
  {Q : ι → Finset ℕ} {U : Finset ℕ} {a b : ι → ℕ} {w C q r : ℕ}
  {s : ℤ} {L R η : ℝ} {D : ModelData Q U a b w C q r s}

/-- Uniform thresholds for both the ordinary comparison and the rare-event bound. -/
structure Estimates (P : ProductInput) (D : ModelData Q U a b w C q r s)
    (H : ι → ℝ) (L R η : ℝ) : Prop where
  comparison : D.Scale H L (R+1)
  large : 1 ≤ L
  enough : 12*(Fintype.card ι:ℝ) + 6 ≤ L
  start : P.threshold ≤ L^η
  small : (Fintype.card ι:ℝ) * (4 * (3*P.R/P.C) / L^η) ≤ 1/2
  band : 2 * ((Fintype.card ι:ℝ) * (4 * (3*P.R/P.C) / L^η)) ≤ L ^ (-(η/3))

theorem estimates_eventually (ι : Type*) [Fintype ι] [Nonempty ι] (P : ProductInput)
    (hl : HumphriesInput) {s : ℤ} (hs : s ≠ 0)
    {F R η : ℝ} (hF : 0 ≤ F) (hR : 0 ≤ R) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ {m u H : ι → ℝ} {U a b C q X},
      Origin m u H U a b C q X s L F R η →
      ∃ D : ModelData (fun i => logPrimes (u i)) U a b (weightCut L R) C q (depth L) s,
        Estimates P D H L R η := by
  filter_upwards [model_scale ι P hl hs hF hR hη, band_small P (Fintype.card ι) hη,
    eventually_ge_atTop (1:ℝ), eventually_ge_atTop (12*(Fintype.card ι:ℝ)+6)]
    with L hc hm hL hk
  intro m u H U a b C q X h
  obtain ⟨D,hd⟩ := hc h
  exact ⟨D,hd,hL,hk,hm.1,hm.2.1,hm.2.2⟩

namespace Estimates

variable (g : Estimates P D H L R η)

include g

omit [Nonempty ι] in
theorem major_nonneg : 0 ≤ ∏ i, H i :=
  prod_nonneg fun i _ => (g.comparison.geometric.length i).le

omit [Nonempty ι] in
theorem cost {x : ℝ} (h : x ≤ 12*(Fintype.card ι:ℝ) + 6) :
    x * (∏ i, H i) * L^(-(R+1)) ≤ (∏ i, H i) * L^(-R) := by
  have hp := g.comparison.positive
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.trans g.enough) g.major_nonneg) (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [mul_comm L, mul_assoc, mul_comm L,← Real.rpow_add_one hp.ne',
    show -(R+1)+1 = -R by ring]

theorem joint {γ : Type*} (Y : Finset γ) (f : Evidence ι U C → γ) :
    (∑ y ∈ Y, |push (box a b) (fun x => f (separate D.common C (record Q C x)).1)
        (modelOnBox q s) y -
      volume a b * singularSeries q s (Fintype.card ι) *
        push univ f (jointLaw (localKinds U q s) (fun _ => True)) y|) ≤
      (∏ i, H i) * L ^ (-R) :=
  (g.comparison.joint Y f).trans (g.cost (by linarith))

theorem plain :
    |(∑ x ∈ box a b, modelOnBox q s x) - volume a b * singularSeries q s (Fintype.card ι)| ≤
      (∏ i, H i) * L ^ (-R) :=
  g.comparison.plain.trans (g.cost (by linarith))

/-- The complete primary failure mass has error proportional to the fair mass.
This is uniform over all disjoint lists satisfying the two endpoint conditions. -/
theorem primary {K : ℕ} (hK : 0 < K) (hR : (Fintype.card ι:ℝ) + η/3 ≤ R)
    (J : ι → Fin 4 → Finset ℕ) (hd : ∀ i, Pairwise (Disjoint on J i))
    (hi : ∀ i, ∀ j ∈ indexedUnion (J i), SiftTuples.band j ⊆ Q i \ U)
    (hl : ∀ i, ∀ j ∈ indexedUnion (J i), L^η ≤ (2:ℝ)^j)
    (hu : ∀ i, ∀ j ∈ indexedUnion (J i), (2:ℝ)^(j+1) ≤ L) :
    |(∑ x ∈ box a b with ∀ i r, ((J i r).filter fun j =>
          ¬emptyBand SiftTuples.band j (x i)).card < K, modelOnBox q s x) -
        volume a b * singularSeries q s (Fintype.card ι) * fairShare J K| ≤
      (∏ i, H i) * (1 + singularSeries q s (Fintype.card ι)) * fairShare J K * L^(-(η/3)) := by
  obtain ⟨ht,hr,hm,_⟩ := P.since g.start
  have hp := g.comparison.positive
  have hx := g.comparison.primary J K hd hi (zero_lt_one.trans_le ht) P.positive
    P.nonneg hr hm hl g.small
  have hβ : bandError J (fun _ => bandRate P.C P.R) ≤ L^(-(η/3)) :=
    (mul_le_mul_of_nonneg_left (error_sum (zero_lt_one.trans_le ht) P.positive P.nonneg J hl)
      (by norm_num : (0:ℝ) ≤ 2)).trans g.band
  have hB := fair_lower g.large hK J hd hu
  have hB₀ := (Real.rpow_nonneg hp.le _).trans hB
  have hs := series_nonneg q s (Fintype.card ι)
  have hV := volume_nonneg D.hab
  have h₁ := mul_le_mul_of_nonneg_left hβ (mul_nonneg (mul_nonneg hV hs) hB₀)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right g.comparison.volume_le hs) hB₀)
    (Real.rpow_nonneg hp.le (-(η/3)))
  have h₃ : L^(-R) ≤ fairShare J K * L^(-(η/3)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hp.le _))
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le g.large (by linarith)
  have h₄ := (g.cost le_rfl).trans (mul_le_mul_of_nonneg_left h₃ g.major_nonneg)
  refine le_trans (le_of_eq ?_) ((hx.trans (add_le_add (h₁.trans h₂) h₄)).trans_eq ?_)
  · congr 5
  · ring

end Estimates

end BeyondBox.TupleBudgets
