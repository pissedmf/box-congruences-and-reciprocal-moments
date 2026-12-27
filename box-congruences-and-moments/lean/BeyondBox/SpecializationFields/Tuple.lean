module

public import BeyondBox.SpecializationFields.Charge
public import BeyondBox.BranchFactors.Grid
public import BoxMoments.Geometry.Height

/-!
# Union of contacts in the Cartesian power and the truncated height inequality
-/

@[expose] public section

noncomputable section

open Finset Real Filter BoxMoments.Geometry BeyondBox.BranchFactors
open scoped Classical

namespace BeyondBox.SpecializationFields

lemma mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h fun p _ _ => log_nonneg_nat p

lemma mass_union (s t : Finset ℕ) : mass (s ∪ t) ≤ mass s + mass t := by
  unfold mass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => log_nonneg_nat p)

theorem mass_biUnion {α : Type*} (s : Finset α) (u : α → Finset ℕ) :
    mass (s.biUnion u) ≤ ∑ i ∈ s, mass (u i) := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (mass_union _ _).trans (add_le_add le_rfl ih)

/-- Common primes in a tuple are charged only once. -/
theorem common_mass {s : ℕ} (u : Fin s → Finset ℕ) (R : Finset ℕ) :
    mass (univ.biUnion u) ≤ mass R + ∑ i, mass (u i \ R) := by
  have hs : univ.biUnion u ⊆ R ∪ univ.biUnion (fun i => u i \ R) := by
    intro p hp
    obtain ⟨i, hi, hu⟩ := mem_biUnion.mp hp
    by_cases hr : p ∈ R
    · exact mem_union_left _ hr
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hu, hr⟩⟩)
  exact (mass_mono hs).trans ((mass_union _ _).trans (add_le_add le_rfl (mass_biUnion _ _)))

variable {τ ι : Type*} [Fintype ι] {m B s : ℕ} {b : BranchData ι m B}
    {A : Reduced τ} {D : τ → ℕ} {bad : Finset ℕ} {pairs : Datum → Prop}

/-- Fixed product of projective lines with its coordinate branch boundary.
The pullback clause means that a generic open contains a principal open
on the affine chart. -/
structure PowerModel (pairs : Datum → Prop) (A : Reduced τ) (bad : Finset ℕ) (s : ℕ) where
  Y : Datum
  allowed : pairs Y
  chart : Chart τ
  lift : (Fin s → τ) → Y.Point
  pull : ∀ P : Y.Point → Prop, (∀ᶠ y in Y.generic, P y) →
    ∃ f : MvPolynomial (Fin s) ℚ, f ≠ 0 ∧ ∀ x,
      MvPolynomial.eval (chart.coord ∘ x) f ≠ 0 → P (lift x)
  C : ℝ
  canonical : ∀ x, (A.r - 2 : ℝ) * (∑ i, log (A.h (x i))) ≤ Y.canonical (lift x) + C
  count : ∀ x, Y.count (lift x) ≤
    mass (univ.biUnion (fun i => (A.F (x i)).primeFactors \ bad)) + C
  ample : ∀ x, Y.ample (lift x) ≤ (∑ i, log (A.h (x i))) + C

theorem PowerModel.tuple_bound (P : PowerModel pairs A bad s)
    (Q : Contacts A D bad b) (hv : Truncated pairs) :
    ∃ (f : MvPolynomial (Fin s) ℚ) (C : ℝ), f ≠ 0 ∧
      ∀ (x : Fin s → τ) (R : Finset ℕ), MvPolynomial.eval (P.chart.coord ∘ x) f ≠ 0 →
        (∀ i, ramified bad (D (x i)) = R) →
        (((B : ℝ) / m - 2) / 2) * (∑ i, log (A.h (x i))) ≤ mass R + C := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr Q.pos
  have hc : 0 < (((B : ℝ) / m - 2) / 2) := by
    have hh : (2 : ℝ) < (B : ℝ) / m := by
      exact (lt_div_iff₀ hm).mpr (by exact_mod_cast b.hyperbolic)
    linarith
  obtain ⟨η, he, he'⟩ := exists_rat_btwn hc
  obtain ⟨E, hE⟩ := hv P.Y P.allowed η (by exact_mod_cast he)
  obtain ⟨f, hf, hp⟩ := P.pull _ hE
  refine ⟨f, 2 * P.C + η * P.C + E + s * Q.overhead, hf, ?_⟩
  intro x R hx hr
  have hu := common_mass (fun i => (A.F (x i)).primeFactors \ bad) R
  have hd := sum_le_sum (s := univ) fun i _ => Q.unramified_mass (x i)
  simp only [hr, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hd
  have hs := mul_le_mul_of_nonneg_right he'.le
    (sum_nonneg (s := univ) fun i _ => log_nonneg (A.h_one (x i)))
  have ha := mul_le_mul_of_nonneg_left (P.ample x) he.le
  linarith only [P.canonical x, P.count x, hp x hx, hu, hd, hs, ha]

end BeyondBox.SpecializationFields
