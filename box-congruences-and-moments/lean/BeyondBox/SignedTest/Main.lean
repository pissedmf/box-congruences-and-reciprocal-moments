module

public import BeyondBox.SignedTest.Survey
public import BeyondBox.SignedTest.Abundance
public import BeyondBox.MultiplierMoment.Endpoint
public import BeyondBox.MultiplierMoment.Removal

/-!
# Truelsen's conjecture and signed primitive averages at nearby fractions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open Filter SparseSieve MultiplierMoment

variable {b C ε c : ℝ} {N M K q : ℕ} {a σ : ℤ}

theorem Scale.window (hd : Scale N M K q a C (radius N b))
    (hp : Parameters b C ε c) (hs : Room N C (radius N b) ε c)
    (hx : Hard N K q (radius N b)) :
    Window N (outer N (radius N b)) (width K (radius N b) c) q b := by
  have hr : 1 ≤ radius N b := by linarith [hs.radius]
  have hr₀ : 0 < radius N b := by linarith
  have heq : (N:ℝ)^b = radius N b^2 := by
    rw [scale_power,show b/2*(2:ℕ) = b by push_cast; ring]
  refine ⟨hd.qpos,div_le_self (by positivity) (one_le_pow₀ hr),
    heq.le.trans (hd.large hr₀),?_,hd.narrow hp hs hx⟩
  exact heq.le.trans ((pow_le_pow_right₀ hr (by norm_num : 2 ≤ 14)).trans (hd.wide hp hs))

/-- The actual families in the tests contain a positive proportion on
the logarithmic scale. -/
theorem abundant_tests (hl : LowerSieve)
    (hp : Parameters b C ε c) (hσ : σ = 1 ∨ σ = -1) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, ∀ (M K q : ℕ) (a : ℤ),
      Scale N M K q a C (radius N b) → Hard N K q (radius N b) →
      d*size (outer N (radius N b)) (width K (radius N b) c) q / Real.log N ≤
        (testSet (radius N b) c N K q a σ).card := by
  obtain ⟨d,hd,h⟩ := Window.sieved hl hp.bpos
  refine ⟨d,hd,?_⟩
  filter_upwards [h,hp.eventual] with N hN hs
  intro M K q a ht hx
  apply hN _ _ _ _ (ht.window hp hs hx)
  rcases hσ with rfl|rfl
  · simpa using ht.cop.neg_left
  · simpa using ht.cop

theorem populated (hl : LowerSieve) :
    Populated := by
  intro b C ε c hp σ hσ
  obtain ⟨d,hd,h⟩ := abundant_tests hl hp hσ
  filter_upwards [h,hp.eventual,eventually_gt_atTop (1:ℕ)] with N hN hs hn
  intro M K q a ht hx
  have hr : 0 < radius N b := by linarith [hs.radius]
  have hpos := (pow_pos hr _).trans_le (ht.area hp hs)
  have hl' := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  exact card_pos.mp (Nat.cast_pos.mp
    ((div_pos (mul_pos hd hpos) hl').trans_le (hN M K q a ht hx)))

/-- C04, Theorem on signed averages. This is an equivalence of conjectural
uniform estimates. The lower linear sieve input is explicit. -/
theorem truelsen_iff_signed (hl : LowerSieve) :
    Truelsen ↔ SignedTests :=
  signed_iff endBound mobBound (populated hl)

theorem truelsen_iff_two_sided (hl : LowerSieve) :
    Truelsen ↔ TwoSidedTests :=
  two_sided_iff endBound mobBound (populated hl)

/-- The normalized one-sided statement. -/
theorem signed_mean (hl : LowerSieve) :
    Truelsen ↔ MeanTest (fun σ x => (σ:ℝ)*x) :=
  (truelsen_iff_signed hl).trans
    (meanTest_iff (populated hl) (fun σ x => (σ:ℝ)*x)
      (fun _ _ _ _ => (mul_div_assoc _ _ _).symm)).symm

/-- The normalized two-sided statement. -/
theorem absolute_mean (hl : LowerSieve) :
    Truelsen ↔ MeanTest (fun _ x => |x|) :=
  (truelsen_iff_two_sided hl).trans
    (meanTest_iff (populated hl) (fun _ x => |x|)
      (fun _ _ _ hy => by rw [abs_div,abs_of_pos hy])).symm

/-- The exact one-sided quarter-power test in the combined paper. -/
theorem quarter_test (hl : LowerSieve) : Truelsen ↔ Survey (fun σ x => (σ:ℝ)*x) :=
  (signed_mean hl).trans (survey_iff_mean _).symm

/-- The two-sided signed-average formulation. -/
theorem quarter_test_absolute (hl : LowerSieve) : Truelsen ↔ Survey (fun _ x => |x|) :=
  (absolute_mean hl).trans (survey_iff_mean _).symm

end BeyondBox.SignedTest
