module

public import BeyondBox.BranchFactors.Grid
public import BeyondBox.BranchFactors.Reduced
public import BoxMoments.Geometry.Height

/-!
# Vojta's inequality on the line and two successive blowups
-/

@[expose] public section

noncomputable section

open Finset Filter Real BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.BranchFactors

variable {τ : Type*} {pairs : Datum → Prop} {A : Reduced τ} {s : ℕ}

/-- Comparison data on the complement of the reduced branch divisor in the line.
Generic opens omit only a bounded-height set of parameters. -/
structure Line (pairs : Datum → Prop) (A : Reduced τ) where
  Y : Datum
  allowed : pairs Y
  lift : τ → Y.Point
  pull : ∀ P : Y.Point → Prop, (∀ᶠ x in Y.generic, P x) →
    ∃ H : ℝ, ∀ t, H ≤ A.h t → P (lift t)
  C : ℝ
  canonical : ∀ t, (A.r - 2 : ℝ) * log (A.h t) ≤ Y.canonical (lift t) + C
  count : ∀ t, Y.count (lift t) ≤ log (radical (A.F t) : ℝ) + C
  ample : ∀ t, Y.ample (lift t) ≤ log (A.h t) + C

theorem Line.pointwise (L : Line pairs A) (hv : Truncated pairs) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, A.W t ≤ C * A.h t ^ (2 + ε) := by
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn he
  obtain ⟨B,hB⟩ := hv L.Y L.allowed η (by exact_mod_cast hη)
  obtain ⟨H,hH⟩ := L.pull _ hB
  let D := 2 * L.C + (η:ℝ) * L.C + B
  refine ⟨max (exp D) (H ^ A.r), (exp_pos _).le.trans (le_max_left _ _),fun t => ?_⟩
  have hh := A.h_pos t
  have hu := A.h_one t
  have hx : 1 ≤ A.h t ^ (2 + ε) := one_le_rpow hu (by linarith)
  rcases le_total H (A.h t) with ht|ht
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hx))
    rw [rpow_def_of_pos hh,← exp_add,← log_le_iff_le_exp (A.W_pos t),A.log_W]
    unfold D
    linarith only [hH t ht,L.canonical t,L.count t,
      mul_le_mul_of_nonneg_left (L.ample t) hη.le,
      mul_le_mul_of_nonneg_right hη'.le (log_nonneg hu)]
  · have h₀ : 0 < H := hh.trans_le ht
    exact ((A.W_le t).trans (pow_le_pow_left₀ hh.le ht _)).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right
        ((exp_pos _).le.trans (le_max_left _ _)) hx))

/-- The arithmetic comparison on the product after blowing up the branch
diagonal and then the strict diagonal. The first exceptional divisor
appears in the reduced boundary, the second does not. -/
structure Blowups (pairs : Datum → Prop) (A : Reduced τ) (s : ℕ) where
  Y : Datum
  allowed : pairs Y
  chart : Chart τ
  lifts : (Fin s → τ) → Y.Point → Prop
  pull : ∀ P : Y.Point → Prop, (∀ᶠ x in Y.generic, P x) →
    ∃ f : MvPolynomial (Fin s) ℚ, f ≠ 0 ∧ ∀ x,
      MvPolynomial.eval (chart.coord ∘ x) f ≠ 0 → ∃ y, lifts x y ∧ P y
  C : ℝ
  N : ℕ
  first : Y.Point → ℝ
  exceptional : Y.Point → ℝ
  canonical : ∀ x y, lifts x y →
    (∑ i, (A.r - 2 : ℝ) * log (A.h (x i))) +
    (((s : ℝ) - 1) + 1 - s) * first y + ((s : ℝ) - 2) * exceptional y ≤
    Y.canonical y + C
  count : ∀ x y, lifts x y →
    Y.count y ≤ (∑ i, log (radical (A.F (x i)) : ℝ)) + C
  ample : ∀ x y, lifts x y →
    Y.ample y ≤ C * (∑ i, log (A.h (x i))) + C
  contact : ∀ x y, lifts x y → ∀ p : ℕ, p.Prime → N < p →
    (∀ i, ¬p ∣ A.F (x i)) → (∀ i j, A.residue p (x i) = A.residue p (x j)) →
    log p ≤ exceptional y + C

/-- A fixed dense open, chosen before any height restrictions. -/
theorem Blowups.comparison (D : Blowups pairs A s) (hs : 3 ≤ s) (hv : Truncated pairs)
    (κ : ℝ) (hk : 0 < κ) :
    ∃ (P : MvPolynomial (Fin s) ℚ) (B : ℝ), P ≠ 0 ∧ ∀ (x : Fin s → τ),
      MvPolynomial.eval (D.chart.coord ∘ x) P ≠ 0 →
      ∀ p : ℕ, p.Prime → D.N < p → (∀ i, ¬p ∣ A.F (x i)) →
      (∀ i j, A.residue p (x i) = A.residue p (x j)) →
      ((s : ℝ) - 2) * log p ≤
      (∑ i, ((2 + κ) * log (A.h (x i)) - log (A.W (x i)))) + B := by
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (div_pos hk (by positivity : 0 < |D.C| + 1))
  have hηC : (η:ℝ) * D.C ≤ κ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hη.le)
      ((lt_div_iff₀ (by positivity : 0 < |D.C| + 1)).mp hη').le
    linarith [le_abs_self D.C]
  obtain ⟨B,hB⟩ := hv D.Y D.allowed η (by exact_mod_cast hη)
  obtain ⟨P,hP,hp⟩ := D.pull _ hB
  refine ⟨P,(s : ℝ) * D.C + η * D.C + B,hP,?_⟩
  intro x hx p hp' hn ha hr
  obtain ⟨y,hy,hv'⟩ := hp x hx
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hl := mul_le_mul_of_nonneg_left (D.contact x y hy p hp' hn ha hr)
    (by linarith : 0 ≤ (s:ℝ)-2)
  have hc := D.canonical x y hy
  have hu := mul_le_mul_of_nonneg_left (D.ample x y hy) hη.le
  have hsum := mul_le_mul_of_nonneg_right hηC
    (sum_nonneg (s := univ) (fun i _ => log_nonneg (A.h_one (x i))))
  simp only [A.log_W, sum_sub_distrib,← mul_sum]
  rw [← mul_sum] at hc
  linarith only [hc,hl,hu,hsum,hv',D.count x y hy]

end BeyondBox.BranchFactors
