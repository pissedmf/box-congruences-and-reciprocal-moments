module

public import BeyondBox.MomentGeometry.Assembly
public import BeyondBox.MomentGeometry.Models

/-!
# The coefficient-uniform regular count and the diagonal specialization
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.ModularMoment
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t r : ℕ}
  {k : Fin t → ℕ} {C₀ C ε : ℝ} {pairs : Datum → Prop}

namespace Arithmetic

open MomentGeometry.Contact

/-- The geometric input is prior to choosing the number of sites.
In particular there is no assumed evaluation, sampled tuple, sign of
a height, dimension excess or numerical comparison. -/
def LargeModels (pairs : Datum → Prop) (ι : Type) [Fintype ι] [DecidableEq ι]
    (d : Fin t → ℕ) (C₀ : ℝ) (r : ℕ) (C : ℝ) :=
  ∀ (K N : ℕ), 3 < K → 2 ≤ N →
    ∀ (θ v : ℚ), 0 < θ → 0 < v → v ≤ 1 →
    ∀ σ : ℝ, 0 < σ → ∀ (A : Series ι d C₀ r C v K)
    (J : Fin t ↪ window ι d) (T : A.Selected J σ),
    ∃ (B : ℕ) (C₁ : ℝ), ∀ R : ℕ, 3 ≤ R →
      ∃ G : Model pairs A J θ σ N R B C₁, G.Charts T

def LargeCase (pairs : Datum → Prop) (ι : Type) [Fintype ι] [DecidableEq ι]
    (d : Fin t → ℕ) (C₀ : ℝ) :=
  ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ Packing ι d C₀ r C ∧ LargeModels pairs ι d C₀ r C

theorem impossible [Nonempty ι] (V : Truncated pairs)
    (large : LargeCase pairs ι k C₀) (X : Excess ι k C₀) : False := by
  obtain ⟨r,C,hc,hp,hm⟩ := large
  obtain ⟨H⟩ := choose_rates ι X.pos X.upper X.margin
  have hk : 0 < H.K := by have := H.length; omega
  have hs := (loss_nonneg ι k H.θ hk).trans_lt H.saving
  obtain ⟨N,⟨P⟩⟩ := buffer (window ι k) hk H.rates
  obtain ⟨A,hA⟩ := series X H hp
  obtain ⟨J⟩ := labels (ι := ι) k
  obtain ⟨T⟩ := A.choose_support J hs.le H.slack hA
  obtain ⟨B,C₁,hM⟩ := hm H.K N H.length P.large H.θ H.v
    (by exact_mod_cast H.rates.pos) (by exact_mod_cast H.pos) (by exact_mod_cast H.cap)
    H.σ hs A J T
  have hgap : loss ι (Lift.degree k J) H.θ (Cluster.rate H.K) < H.σ := by
    rw [loss,padded]
    exact H.saving
  obtain ⟨R,hR⟩ := gap (Block ι r) B C₁ hgap
  obtain ⟨G,hG⟩ := hM R hR.1
  exact G.conflict hG P H.rates hR hc hs V

theorem large_case [Nonempty ι] (he : 0 < ε) (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (V : Truncated pairs) (large : LargeCase pairs ι k C₀) :
    Estimate ι k C₀ ε (fun N p => ¬ Small k N p) := by
  by_contra bad
  obtain ⟨X⟩ := escape (bound_max ht hk) he bad
  exact impossible V large X

/-- Proposition 2, conditional on fixed-pair truncation, the sparse
base case and the explicitly listed model realizations. -/
theorem proposition_two [Nonempty ι] (he : 0 < ε) (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (V : Truncated pairs) (small : SmallCase ι k C₀) (large : LargeCase pairs ι k C₀) :
    Estimate ι k C₀ ε (fun _ _ => True) :=
  join (small_case he hk ht small) (large_case he hk ht V large)

end Arithmetic

open Arithmetic

def LargeInput (pairs : Datum → Prop) (k : Fin t → ℕ) (C₀ : ℝ) :=
  ∀ I : Finset (Fin (∑ j, k j)), I.Nonempty → LargeCase pairs I k C₀

theorem large_regular (he : 0 < ε) (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (V : Truncated pairs) (small : SmallInput k C₀) (large : LargeInput pairs k C₀) :
    RegularInput k (fun _ _ => True) ε C₀ := by
  intro I h
  let : Nonempty I := nonempty_coe_sort.mpr h
  exact to_restricted (proposition_two he hk ht V (small I h) (large I h))

theorem model_regular (he : 0 < ε) (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (V : Truncated pairs) (small : SmallModels pairs k C₀) (large : LargeInput pairs k C₀) :
    RegularInput k (fun _ _ => True) ε C₀ :=
  large_regular he hk ht V (small.input hk ht V) large

end BeyondBox.MomentGeometry
