module

public import BeyondBox.SelbergArc.Parseval
public import BeyondBox.SelbergArc.Coefficients

/-!
# Finite Fourier bounds for translated arc counts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SelbergArc

open Pairs Pairs.Size Pairs.Variance MeasureTheory
open Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler

variable {ι : Type*}

def freq (s : Finset ι) (ξ : ι → ℝ) (h : ℕ) : ℂ := ∑ i ∈ s, e (h * ξ i)

/-- The two explicit bounds for the centered count, indexed by `σ = ±1`. -/
def envelope (s : Finset ι) (ξ : ι → ℝ) (M : ℕ) (σ u p : ℝ) :=
  poly M (σ * ((s.card:ℝ)/(M+1))) (fun h => coeff M σ u p h * freq s ξ h)

theorem good_envelope (s : Finset ι) (ξ : ι → ℝ) (M : ℕ) (σ u p : ℝ) :
    Good (envelope s ξ M σ u p) := good_poly ..

theorem sum_tone_translate (s : Finset ι) (ξ : ι → ℝ) (h : ℕ) (z : ℂ) (y : ℝ) :
    ∑ i ∈ s, tone h z (ξ i - y) = tone (-h) (z * freq s ξ h) y := by
  rw [tone, freq, mul_sum, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tone, mul_assoc, ← e_add, show (h:ℝ)*ξ i + -(h:ℝ)*y = h*(ξ i-y) by ring]

theorem sum_approximant (s : Finset ι) (ξ : ι → ℝ) (M : ℕ) (σ u p y : ℝ) :
    ∑ i ∈ s, approximant M σ u p (ξ i - y) = envelope s ξ M σ u p y := by
  simp only [approximant, sum_add_distrib, sum_const, nsmul_eq_mul, envelope, poly, series]
  rw [sum_comm]
  congr 1
  · ring
  exact sum_congr rfl (fun h _ => sum_tone_translate s ξ h _ y)

/-- This permits arbitrary choices at the interval endpoints. -/
def Between (s : Finset ι) (ξ : ι → ℝ) (u p : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ y, (∑ i ∈ s, periodicIntervalIndicator (Set.Ioo u (u+p)) (ξ i - y)) ≤ F y ∧
    F y ≤ ∑ i ∈ s, periodicIntervalIndicator (Set.Icc u (u+p)) (ξ i - y)

theorem periodic_mono {A B : Set ℝ} (h : A ⊆ B) (x : ℝ) :
    periodicIntervalIndicator A x ≤ periodicIntervalIndicator B x := by
  rw [periodicIntervalIndicator_eq, periodicIntervalIndicator_eq]
  split_ifs with hA hB
  · exact le_rfl
  · exact (hB (hA.imp fun _ hk => h hk)).elim
  · exact zero_le_one
  exact le_rfl

theorem between_count (s : Finset ι) (ξ : ι → ℝ) (u p : ℝ) :
    Between s ξ u p (fun y => count s ξ y u p) := by
  intro y
  have h : count s ξ y u p =
      ∑ i ∈ s, periodicIntervalIndicator (Set.Ico u (u+p)) (ξ i - y) := by
    simp only [count, periodicIntervalIndicator_eq]
  simp only [h]
  exact ⟨sum_le_sum (fun _ _ => periodic_mono Set.Ioo_subset_Ico_self _),
    sum_le_sum (fun _ _ => periodic_mono Set.Ico_subset_Icc_self _)⟩

variable {s : Finset ι} {ξ : ι → ℝ} {u p : ℝ} {F : ℝ → ℝ}

theorem Between.bounds (hF : Between s ξ u p F) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (M : ℕ) (y : ℝ) :
    envelope s ξ M (-1) u p y ≤ F y - s.card*p ∧
      F y - s.card*p ≤ envelope s ξ M 1 u p y := by
  have hu : u ≤ u+p := le_add_of_nonneg_right hp
  have hl : u+p-u ≤ 1 := by linarith
  have hlower := (sum_le_sum (s := s) fun i _ =>
    intervalMinorant_le_periodicIntervalIndicator_Ioo M hu hl (ξ i - y)).trans (hF y).1
  have hupper := (hF y).2.trans (sum_le_sum fun i _ =>
    periodicIntervalIndicator_Icc_le_intervalMajorant M hu hl (ξ i - y))
  rw [← sum_approximant, ← sum_approximant]
  simp only [← approx_lower, ← approx_upper, sum_sub_distrib, sum_const, nsmul_eq_mul]
  exact ⟨sub_le_sub hlower le_rfl, sub_le_sub hupper le_rfl⟩

private theorem squeeze_sq {x a b : ℝ} (hl : a ≤ x) (hu : x ≤ b) : x^2 ≤ a^2 + b^2 := by
  rcases le_total x 0 with hn | hp
  · have h := pow_le_pow_left₀ (neg_nonneg.mpr hn) (neg_le_neg hl) 2
    rw [neg_sq, neg_sq] at h
    exact h.trans (le_add_of_nonneg_right (sq_nonneg _))
  exact (pow_le_pow_left₀ hp hu 2).trans (le_add_of_nonneg_left (sq_nonneg _))

variable {M : ℕ}

/-- A pointwise estimate for arbitrary interval endpoints. -/
theorem Between.discrepancy_weighted (hF : Between s ξ u p F) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {w : ℕ → ℝ} (hw : ∀ σ : ℝ, |σ| = 1 → ∀ h ∈ segmentN M, ‖coeff M σ u p h‖ ≤ w h)
    (y : ℝ) :
    |F y - s.card*p| ≤ (s.card:ℝ)/(M+1) + ∑ h ∈ segmentN M, w h * ‖freq s ξ h‖ := by
  have bound (σ : ℝ) (hs : |σ| = 1) :
      |envelope s ξ M σ u p y| ≤
        (s.card:ℝ)/(M+1) + ∑ h ∈ segmentN M, w h * ‖freq s ξ h‖ := by
    unfold envelope
    refine (abs_poly_le ..).trans ?_
    rw [abs_mul, hs, one_mul, abs_of_nonneg (by positivity)]
    refine add_le_add le_rfl (sum_le_sum fun h hh => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hw σ hs h hh) (norm_nonneg _)
  obtain ⟨hl,hu⟩ := hF.bounds hp hp1 M y
  exact abs_le.mpr ⟨(abs_le.mp (bound (-1) (by simp))).1.trans hl,
    hu.trans (abs_le.mp (bound 1 abs_one)).2⟩

/-- The integral estimate allows all endpoint choices for which the count is
measurable and bounded. The constant term does not mix with the modes. -/
theorem Between.variance_weighted (hF : Between s ξ u p F) (hg : Good F)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {w : ℕ → ℝ} (hw : ∀ σ : ℝ, |σ| = 1 → ∀ h ∈ segmentN M, ‖coeff M σ u p h‖ ≤ w h) :
    avg (fun y => (F y - s.card*p)^2) ≤
      2 * ((s.card:ℝ)/(M+1))^2 + ∑ h ∈ segmentN M, (w h)^2 * ‖freq s ξ h‖^2 := by
  let R := ∑ h ∈ segmentN M, (w h)^2 * ‖freq s ξ h‖^2
  have bound (σ : ℝ) (hs : |σ| = 1) :
      avg (fun y => (envelope s ξ M σ u p y)^2) ≤
        ((s.card:ℝ)/(M+1))^2 + (1/2) * R := by
    unfold envelope
    rw [avg_poly_sq, mul_pow, ← sq_abs σ, hs, one_pow, one_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine sum_le_sum fun h hh => ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hw σ hs h hh) 2) (sq_nonneg _)
  have hs := (good_envelope s ξ M (-1) u p).sq
  have ht := (good_envelope s ξ M 1 u p).sq
  refine (avg_mono (hg.sub (good_const _)).sq (good_add hs ht)
    (fun y => squeeze_sq (hF.bounds hp hp1 M y).1 (hF.bounds hp hp1 M y).2)).trans ?_
  rw [avg_add hs ht]
  exact (add_le_add (bound (-1) (by simp)) (bound 1 abs_one)).trans_eq (by unfold R; ring)

theorem Between.discrepancy_le (hF : Between s ξ u p F) (y : ℝ)
    (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1) :
    |F y - s.card*p| ≤ 4 * ((s.card:ℝ)/M +
      ∑ h ∈ segmentN M, min p (1/(h:ℝ)) * ‖freq s ξ h‖) := by
  have he : 0 ≤ p := (by positivity : 0 ≤ 1/(M:ℝ)).trans hp
  refine (hF.discrepancy_weighted he hp1
    (w := fun h => 4 * min p (1/(h:ℝ))) (M := M)
    (fun _ hs _ hh => norm_coeff_short hh hs u hp) y).trans ?_
  rw [mul_add, mul_sum]
  refine add_le_add ?_ (le_of_eq (sum_congr rfl fun _ _ => mul_assoc ..))
  have h : (s.card:ℝ)/(M+1) ≤ (s.card:ℝ)/M :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact h.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem Between.variance_le (hF : Between s ξ u p F) (hg : Good F)
    (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1) :
    avg (fun y => (F y - s.card*p)^2) ≤ 16 * (((s.card:ℝ)/M)^2 +
      ∑ h ∈ segmentN M, (min p (1/(h:ℝ)))^2 * ‖freq s ξ h‖^2) := by
  have he : 0 ≤ p := (by positivity : 0 ≤ 1/(M:ℝ)).trans hp
  refine (hF.variance_weighted hg he hp1
    (w := fun h => 4 * min p (1/(h:ℝ))) (M := M)
    (fun _ hs _ hh => norm_coeff_short hh hs u hp)).trans ?_
  rw [mul_add, mul_sum]
  refine add_le_add ?_ (le_of_eq (sum_congr rfl fun _ _ => by ring))
  have h : (s.card:ℝ)/(M+1) ≤ (s.card:ℝ)/M :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) h 2)
    (sq_nonneg _) (by norm_num)

/-- All centers satisfy the same discrepancy bound. -/
theorem discrepancy_le (s : Finset ι) (ξ : ι → ℝ) (y u : ℝ)
    {M : ℕ} {p : ℝ} (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1) :
    |count s ξ y u p - s.card*p| ≤ 4 * ((s.card:ℝ)/M +
      ∑ h ∈ segmentN M, min p (1/(h:ℝ)) *
        ‖∑ i ∈ s, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖) :=
  (between_count s ξ u p).discrepancy_le y hM hp hp1

/-- Finite-frequency centered second moment of the half-open interval count. -/
theorem variance_le (s : Finset ι) (ξ : ι → ℝ) (u : ℝ)
    {M : ℕ} {p : ℝ} (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1) :
    (∫ y in Set.Ico (0:ℝ) 1, (count s ξ y u p - s.card*p)^2) ≤
      16 * (((s.card:ℝ)/M)^2 + ∑ h ∈ segmentN M,
        (min p (1/(h:ℝ)))^2 * ‖∑ i ∈ s, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2) :=
  (between_count s ξ u p).variance_le (count_good s ξ u p) hM hp hp1

end BeyondBox.SelbergArc
