module

public import BeyondBox.RadicalBound.Tail
public import BeyondBox.RadicalBound.Diagonal
public import BoxMoments.Vojta.Specialization

/-!
# Uniform radical and truncation estimates from fixed-pair models
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open BoxMoments OAI.NumberTheory.Vojta

variable {A : Type*} {height : A → ℝ} {F kernel m : A → ℕ} {n j : ℕ}

/-- Concrete fixed-pair presentations in the sense of Box Moments.
The line and all diagonal models can be supplied before choosing an
exponent or prime. No estimate for the radical count is a field. -/
structure Models (height : A → ℝ) (F : A → ℕ) (n j : ℕ) where
  line : Line height F n j
  lineModel : BoxMoments.Vojta.Presentation line.Y
  product : ∀ s : ℕ, 3 ≤ s → Diagonal height F n j s
  productModel : ∀ s hs, BoxMoments.Vojta.Presentation (product s hs).Y

/-- Exactly the instances of the rational fixed-pair inequality used
in the comparison. The tuple length may depend on the target saving
but is fixed before any arithmetic cutoff. -/
def Models.Fixed (M : Models height F n j) : Prop :=
  M.line.Y.inequality ∧ ∀ s hs, (M.product s hs).Y.inequality

/-- Obtain those instances from the external bounded-degree statement
via the compatible presentations and Box Moments' specialization. -/
theorem Models.specialize (M : Models height F n j) (v : TruncatedHeightInequality) :
    M.Fixed :=
  ⟨BoxMoments.Vojta.specialize v _ M.lineModel,
    fun s hs => BoxMoments.Vojta.specialize v _ (M.productModel s hs)⟩

/-- Use the fixed-pair hypothesis of the synthesis directly. -/
theorem Models.estimates_of_fixed (M : Models height F n j) (g : Growth height F n)
    (v : M.Fixed) : Pointwise height F n j ∧ Density height F n j := by
  refine ⟨M.line.pointwise g v.1, density_of_comparisons g ?_⟩
  exact fun s hs => (M.product s hs).comparison hs g (v.2 s hs)

/-- The height input yields both the one-point inequality and the
simultaneous estimate. Existence of the geometric presentations remains
a separate obligation. -/
theorem Models.estimates (M : Models height F n j) (g : Growth height F n)
    (v : TruncatedHeightInequality) :
    Pointwise height F n j ∧ Density height F n j :=
  M.estimates_of_fixed g (M.specialize v)

/-- The multiplicative radical estimate including the uniform dyadic tail. -/
theorem Models.radical (M : Models height F n j) (g : Growth height F n)
    (v : TruncatedHeightInequality) (ε : ℝ) (he : 0 < ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x, weight height F n x ≤ C * height x ^ ((j : ℝ) + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 2 ≤ H → 1 ≤ Y → ∀ S : Finset A,
      (∀ x ∈ S, H ≤ height x ∧ height x < 2 * H ∧ Y ≤ weight height F n x) →
      (S.card : ℝ) ≤ C * H ^ ε * (1 + H ^ j / Y)) := by
  obtain ⟨hp, hd⟩ := M.estimates g v
  exact ⟨hp.bound g ε he, hd.dyadic g ε he⟩

/-- Both uniform power savings at the numerical cutoffs of the twist paper. -/
theorem Models.truncate (M : Models height F n j) (g : Growth height F n)
    (v : TruncatedHeightInequality) (hf : ∀ x, F x = kernel x * m x ^ 2)
    (hj : 0 < j) (hj' : j ≤ 2) (hn : 2 * j < n) :
    Saving j (fun T x => T ^ (1 + 1/400 : ℝ) < height x ∧ (kernel x : ℝ) ≤ T ^ (n : ℝ)) ∧
    Saving j (fun T x => height x ≤ T ^ (1 + 1/400 : ℝ) ∧ T ^ (1/100 : ℝ) < (m x : ℝ)) := by
  obtain ⟨hp, hd⟩ := M.estimates g v
  exact hd.truncate hp g hf hj hj' hn

end BeyondBox.RadicalBound
