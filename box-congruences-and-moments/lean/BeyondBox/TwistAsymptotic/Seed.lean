module

public import BeyondBox.TwistAsymptotic.Scale
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Tactic.Ring

/-!
# Selection of root triples and the regular sieve losses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

variable {ι Ω : Type*}

theorem discard_le (V B : Finset Ω) :
    (V.card : ℝ) - B.card ≤ ((V \ B).card : ℝ) := by
  have hsub : V ⊆ (V \ B) ∪ B := by
    intro x hx
    by_cases hb : x ∈ B
    · exact mem_union.mpr (Or.inr hb)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx, hb⟩))
  rw [sub_le_iff_le_add]
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

theorem union_cost (I : Finset ι) (V : ι → Finset Ω) (f : ι → ℝ)
    (h : ∀ i ∈ I, ((V i).card : ℝ) ≤ f i) :
    ((I.biUnion V).card : ℝ) ≤ ∑ i ∈ I, f i := by
  refine le_trans ?_ (sum_le_sum h)
  rw [← Nat.cast_sum]
  exact_mod_cast card_biUnion_le

/-- A theta-labelled box before the shared-prime and inverse-prime exclusions.
The mass inputs are taken before the final restrictions. -/
structure Moduli (Ω : Type*) (M : ℝ) where
  all : Finset Ω
  common : Finset Ω
  inversePrimes : Ω → ℝ
  nonneg : ∀ j ∈ all, 0 ≤ inversePrimes j
  mean : 2 * M ≤ (all.card : ℝ)
  overlap : (common.card : ℝ) ≤ M / 2
  weighted : (∑ j ∈ all, inversePrimes j) ≤ M / 200

def Moduli.selected {M : ℝ} (u : Moduli Ω M) : Finset Ω :=
  (u.all \ u.common).filter fun j => u.inversePrimes j < 1 / 100

theorem Moduli.mass {M : ℝ} (u : Moduli Ω M) :
    M ≤ (u.selected.card : ℝ) := by
  let B := u.all.filter fun j => 1 / 100 ≤ u.inversePrimes j
  have he : (B.card : ℝ) * (1 / 100) ≤ M / 200 := by
    calc
      _ = ∑ _j ∈ B, (1 / 100 : ℝ) := by simp
      _ ≤ ∑ j ∈ B, u.inversePrimes j := sum_le_sum fun _ hj => (mem_filter.mp hj).2
      _ ≤ ∑ j ∈ u.all, u.inversePrimes j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => u.nonneg j hj
      _ ≤ _ := u.weighted
  have hsub : (u.all \ u.common) \ B ⊆ u.selected := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hj
    exact mem_filter.mpr ⟨h₁, lt_of_not_ge (fun h =>
      h₂ (mem_filter.mpr ⟨(mem_sdiff.mp h₁).1, h⟩))⟩
  refine le_trans ?_ (by exact_mod_cast card_le_card hsub :
    (((u.all \ u.common) \ B).card : ℝ) ≤ (u.selected.card : ℝ))
  linarith [discard_le (u.all \ u.common) B, discard_le u.all u.common, u.mean, u.overlap]

/-- One modulus in the crossing argument. These are the regular tests
only. Failures of quadratic distribution in the common-prime test are
charged after combining all moduli. -/
structure RegularCensus (Ω ι : Type*) (t W C : ℝ) where
  candidates : Finset Ω
  tests : Finset ι
  rejects : ι → Finset Ω
  T : ℝ
  ratio : ι → ℝ
  err : ι → ℝ
  nonneg : 0 ≤ T
  size : W ≤ C * t ^ 7 * T
  initial : |(candidates.card : ℝ) - T| ≤ C * W / t ^ 14
  removal : ∀ i ∈ tests, ((rejects i).card : ℝ) ≤ T * ratio i + err i
  density : (∑ i ∈ tests, ratio i) ≤ 1 / 4
  errors : (∑ i ∈ tests, err i) ≤ C * W / t ^ 9

namespace RegularCensus

variable {t W C : ℝ} (s : RegularCensus Ω ι t W C)

def survives : Finset Ω := s.candidates \ s.tests.biUnion s.rejects

theorem retained (ht : 1 ≤ t) (hc : 0 ≤ C) (htc : 4 * C ≤ t) (hw : 0 ≤ W) :
    s.T / 2 ≤ (s.survives.card : ℝ) := by
  have ht' := one_pos.trans_le ht
  have h₀ := s.nonneg
  have h₁ : C * W / t ^ 14 ≤ C * W / t ^ 9 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ ht (by decide))
  have h₂ : C * W / t ^ 9 ≤ s.T / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc
      _ ≤ C * (C * t ^ 7 * s.T) * 16 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left s.size hc) (by norm_num)
      _ = (4 * C) ^ 2 * (t ^ 7 * s.T) := by ring
      _ ≤ t ^ 2 * (t ^ 7 * s.T) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htc 2) (by positivity)
      _ = _ := by ring
  have hrej := union_cost s.tests s.rejects (fun i => s.T * s.ratio i + s.err i) s.removal
  rw [sum_add_distrib, ← mul_sum] at hrej
  have hm := mul_le_mul_of_nonneg_left s.density h₀
  refine le_trans ?_ (discard_le s.candidates (s.tests.biUnion s.rejects))
  linarith [(abs_le.mp s.initial).1, s.errors]

end RegularCensus
end BeyondBox.TwistAsymptotic
