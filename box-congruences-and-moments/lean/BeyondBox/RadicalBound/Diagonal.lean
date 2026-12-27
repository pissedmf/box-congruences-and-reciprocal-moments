module

public import BeyondBox.RadicalBound.Open
public import BeyondBox.RadicalBound.Model
public import Mathlib.Tactic.LinearCombination

/-!
# Fixed-pair comparisons on the line and the double blowup
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound


section

variable {A : Type*}

namespace Pair

def sign (x : Pair) : Bool := decide (x.a < 0 ∨ (x.a = 0 ∧ x.b < 0))

def tag (x : Pair) : Bool × Bool := (decide (x.b = 0), x.sign)

/-- The two cases with denominator zero are distinguished before using
the affine quotient. -/
theorem determinant_zero {x y : Pair} (hs : x.slope = y.slope) (ht : x.tag = y.tag) :
    x.a * y.b = y.a * x.b := by
  have hb : x.b = 0 ↔ y.b = 0 := by
    simpa [tag] using congrArg Prod.fst ht
  by_cases hx : x.b = 0
  · simp [hx, hb.mp hx]
  have hx' : (x.b : ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y.b : ℚ) ≠ 0 := by exact_mod_cast mt hb.mpr hx
  exact_mod_cast (div_eq_div_iff hx' hy').mp hs

/-- A primitive representative is determined by its slope, its sign and
whether its denominator is zero. -/
theorem eq_of_slope_tag {x y : Pair} (hx : IsCoprime x.a x.b) (hy : IsCoprime y.a y.b)
    (hs : x.slope = y.slope) (ht : x.tag = y.tag) : x = y := by
  have hdet := determinant_zero hs ht
  obtain ⟨c, d, h⟩ := hx
  obtain ⟨e, f, h'⟩ := hy
  let m := c * y.a + d * y.b
  have ha : m * x.a = y.a := by
    unfold m
    linear_combination d * hdet + y.a * h
  have hb : m * x.b = y.b := by
    unfold m
    linear_combination -c * hdet + y.b * h
  have hu : m ∣ 1 := by
    use e * x.a + f * x.b
    rw [mul_add, mul_left_comm m e, mul_left_comm m f, ha, hb, h']
  have ht' : (x.a < 0 ∨ (x.a = 0 ∧ x.b < 0)) ↔
      y.a < 0 ∨ (y.a = 0 ∧ y.b < 0) := by
    have he := congrArg Prod.snd ht
    change decide (x.a < 0 ∨ (x.a = 0 ∧ x.b < 0)) =
      decide (y.a < 0 ∨ (y.a = 0 ∧ y.b < 0)) at he
    exact ⟨fun h => of_decide_eq_true (he ▸ decide_eq_true h),
      fun h => of_decide_eq_true (he.symm ▸ decide_eq_true h)⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hu) with hm | hm
  · rw [hm, one_mul] at ha hb
    exact Pair.ext ha hb
  · rw [hm, neg_one_mul] at ha hb
    exact Pair.ext (by omega) (by omega)

/-- The chart works both before and after the choice of a common sign.
The value zero of the slope can also represent the direction at infinity,
which may be excluded from the chosen open by a polynomial factor. -/
def chart (rep : A → Pair) (hinj : Function.Injective rep)
    (hprim : ∀ x, IsCoprime (rep x).a (rep x).b) : Chart A where
  coordinate x := (rep x).slope
  mult := 4
  fibers S q h := by
    let f (x : A) := (rep x).tag
    have h₀ : Set.InjOn f (S : Set A) := fun x hx y hy he =>
      hinj (eq_of_slope_tag (hprim x) (hprim y) ((h x hx).trans (h y hy).symm) he)
    have h₁ := card_le_univ (S.image f)
    rw [card_image_iff.mpr h₀] at h₁
    simpa using h₁

end Pair

end

section

open Real BoxMoments.Geometry

/-- Each prime charged by the truncated count is a divisor of at least
one coordinate value. This does not require disjoint prime supports. -/
theorem count_le_sum {s : ℕ} (Y : FixedPair) (z : InteriorPoint Y.π Y.D) (f : Fin s → ℕ)
    (h : ∀ p ∈ Y.contacts z, ∃ i, p ∈ (f i).primeFactors) :
    Y.count z ≤ ∑ i, log (UniqueFactorizationMonoid.radical (f i) : ℕ) := by
  let w (p : ℕ) (i : Fin s) := if p ∈ (f i).primeFactors then log (p : ℝ) else 0
  calc
    _ ≤ ∑ p ∈ Y.contacts z, ∑ i, w p i := by
      apply sum_le_sum
      intro p hp
      obtain ⟨i, hi⟩ := h p hp
      have h₀ : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (Y.prime z p hp).pos)
      have h₁ : ∀ i ∈ univ, 0 ≤ w p i := fun i _ => by unfold w; split <;> simp [h₀]
      simpa only [w, ite_eq_left hi] using single_le_sum h₁ (mem_univ i)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      unfold w
      rw [← sum_filter]
      exact log_sum_le fun _ hp => (mem_filter.mp hp).2

variable {A : Type*} {height : A → ℝ} {F : A → ℕ} {n j : ℕ}

/-- Data for the line with its reduced boundary. Take the ample bundle
of degree one. Omit the bad primes when choosing the compatible pair. -/
structure Line (height : A → ℝ) (F : A → ℕ) (n j : ℕ) where
  Y : FixedPair
  point : A → InteriorPoint Y.π Y.D
  chart : Chart A
  inverse : BoxMoments.Birational.Chart Y (MvPolynomial (Fin 1) ℚ)
  identifies : ∀ x (h : MvPolynomial.eval (fun _ : Fin 1 => chart.coordinate x) inverse.d ≠ 0),
    point x = inverse.point ⟨MvPolynomial.eval (fun _ : Fin 1 => chart.coordinate x), h⟩
  cost : ℝ
  canonical : ∀ x, ((n : ℝ) - j) * log (height x) ≤ Y.hKD (point x) + cost
  ample : ∀ x, Y.hA (point x) ≤ log (height x) + cost
  contacts : ∀ x, Y.contacts (point x) ⊆ (F x).primeFactors

theorem Line.finite (L : Line height F n j) :
    ∀ Z : Set L.Y.X, IsClosed Z → Z ≠ Set.univ →
      ∃ E : Finset A, ∀ x, x ∉ E → L.Y.point (L.point x) ∉ Z :=
  finite_exception L.chart L.inverse L.point L.identifies

/-- The exceptional set on the line is finite. Its contribution is
absorbed uniformly before a height or square cutoff is specified. -/
theorem Line.pointwise (L : Line height F n j) (g : Growth height F n)
    (hv : L.Y.inequality) : Pointwise height F n j := by
  intro ε he
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn he
  obtain ⟨Z, hz, hp, C, hc⟩ := hv η (by exact_mod_cast hη)
  obtain ⟨E, hE⟩ := L.finite Z hz hp
  let B := ∑ x ∈ E, |score height F n j x|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max B (C + L.cost + η * L.cost), hB.trans (le_max_left _ _), fun x => ?_⟩
  by_cases hx : x ∈ E
  · have h₀ : |score height F n j x| ≤ B :=
      single_le_sum (f := fun y => |score height F n j y|) (fun _ _ => abs_nonneg _) hx
    linarith only [neg_le_abs (score height F n j x), h₀, mul_nonneg he.le (g.log_nonneg x),
      le_max_left B (C + L.cost + η * L.cost)]
  have hc' := hc (L.point x) (hE x hx)
  have hn : L.Y.count (L.point x) ≤ log (UniqueFactorizationMonoid.radical (F x) : ℕ) :=
    log_sum_le (L.contacts x)
  unfold score
  linarith only [hc', hn, L.canonical x, mul_le_mul_of_nonneg_left (L.ample x) hη.le,
    mul_le_mul_of_nonneg_right hη'.le (g.log_nonneg x),
    le_max_right B (C + L.cost + η * L.cost)]

end

open Real BoxMoments.Geometry

variable {A : Type*} {height : A → ℝ} {F : A → ℕ} {n j s : ℕ}

/-- A fixed double blowup with prescribed sections, metrics and local charts.
The lifts cover the same fixed principal open, independently of the
exceptional sets and all arithmetic thresholds. -/
structure Diagonal (height : A → ℝ) (F : A → ℕ) (n j s : ℕ) where
  Y : FixedPair
  rep : A → Pair
  injective : Function.Injective rep
  primitive : ∀ u, IsCoprime (rep u).a (rep u).b
  Ω : Type
  x : Ω → Fin s → A
  point : Ω → InteriorPoint Y.π Y.D
  inverse : BoxMoments.Birational.Chart Y (MvPolynomial (Fin s) ℚ)
  realize : ∀ t (h : MvPolynomial.eval ((Pair.slope ∘ rep) ∘ t) inverse.d ≠ 0), ∃ z : Ω,
    x z = t ∧ point z = inverse.point ⟨MvPolynomial.eval ((Pair.slope ∘ rep) ∘ t), h⟩
  contacts : ∀ z, ∀ p ∈ Y.contacts (point z), ∃ i, p ∈ (F (x z i)).primeFactors
  first : Order s 1 s
  second : Order (s - 1) 0 0
  priorHeight : Ω → ℝ
  metric : ExceptionalMetric rep F x
  cost : ℝ
  slope : ℝ
  positive : 0 < slope
  canonical : ∀ z, ((n : ℝ) - j) * (∑ i, log (height (x z i))) +
    discrepancy first second (priorHeight z) (metric.effective.height z) ≤
    Y.hKD (point z) + cost
  ample : ∀ z, Y.hA (point z) ≤ slope * (∑ i, log (height (x z i))) + cost

theorem Diagonal.lift (D : Diagonal height F n j s) :
    ∀ Z : Set D.Y.X, IsClosed Z → Z ≠ Set.univ →
      ∃ P : MvPolynomial (Fin s) ℚ, P ≠ 0 ∧ ∀ t : Fin s → A,
        MvPolynomial.eval ((Pair.slope ∘ D.rep) ∘ t) P ≠ 0 →
        ∃ z : D.Ω, D.x z = t ∧ D.Y.point (D.point z) ∉ Z :=
  lift_exception (Pair.slope ∘ D.rep) D.inverse D.x D.point D.realize

/-- Derive the comparison before taking a residue class or choosing
a prime. The rational exponent in the height input is chosen after the
fixed ample slope. -/
theorem Diagonal.comparison (D : Diagonal height F n j s)
    (hs : 3 ≤ s) (g : Growth height F n) (hv : D.Y.inequality)
    (γ : ℝ) (hγ : 0 < γ) : Nonempty (Comparison height F n j s γ) := by
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn (div_pos hγ D.positive)
  obtain ⟨Z, hz, hp, C, hc⟩ := hv η (by exact_mod_cast hη)
  obtain ⟨P, hP, hlift⟩ := D.lift Z hz hp
  obtain ⟨B, -, he⟩ := D.metric.lower
  refine ⟨⟨Pair.chart D.rep D.injective D.primitive, P, hP,
    fun p x => Pair.residue p (D.rep x), D.metric.bad,
    C + (1 + (η : ℝ)) * D.cost + ((s : ℝ) - 2) * B, ?_⟩⟩
  intro t ht
  obtain ⟨z, rfl, hZ⟩ := hlift t ht
  intro p hprime hb hf heq
  have hE := he z p hprime hb hf heq
  have hK := D.canonical z
  rw [discrepancy_eq hs] at hK
  have hN := count_le_sum D.Y (D.point z) (fun i => F (D.x z i)) (D.contacts z)
  have hs' : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  have ha := mul_le_mul_of_nonneg_left (D.ample z) hη.le
  have hu := mul_le_mul_of_nonneg_right ((lt_div_iff₀ D.positive).mp hη').le
    (show 0 ≤ ∑ i, log (height (D.x z i)) from sum_nonneg fun _ _ => g.log_nonneg _)
  have hd := mul_le_mul_of_nonneg_left hE (by linarith only [hs'] : 0 ≤ (s : ℝ) - 2)
  unfold score
  rw [sum_sub_distrib, ← mul_sum]
  linarith only [hd, hK, hN, ha, hu, hc (D.point z) hZ]

end BeyondBox.RadicalBound
