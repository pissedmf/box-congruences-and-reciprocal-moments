module

public import BeyondBox.MultiplierMoment.Subpower

/-!
# Integer intervals after dilation and removal of nonunits
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs.Hyperbola

/-- Any finite interval, with either endpoint allowed to be negative. -/
def Interval (I : Finset ℤ) : Prop := ∃ x y : ℤ, x ≤ y ∧ I = Ioc x y

theorem interval_initial (K : ℕ) : Interval (initial K) := by
  refine ⟨0, K, by omega, ?_⟩
  ext t
  rw [mem_initial, mem_Ioc]
  omega

/-- Pullback by multiplication by a positive integer. -/
def slice (d : ℕ) (I : Finset ℤ) : Finset ℤ :=
  (I.filter fun x => (d : ℤ) ∣ x).image (fun x => x / (d : ℤ))

variable {d q : ℕ} {I J : Finset ℤ}

theorem mem_slice (hd : 0 < d) {x : ℤ} : x ∈ slice d I ↔ (d : ℤ) * x ∈ I := by
  have hp : (d : ℤ) ≠ 0 := by positivity
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨hi, he⟩ := mem_filter.mp hy
    rwa [Int.mul_ediv_cancel' he]
  intro hx
  exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hx, dvd_mul_right _ _⟩, Int.mul_ediv_cancel_left _ hp⟩

theorem slice_sum {R : Type*} [AddCommMonoid R] (hd : 0 < d) (I : Finset ℤ) (f : ℤ → R) :
    ∑ x ∈ slice d I, f (d * x) = ∑ x ∈ I with (d : ℤ) ∣ x, f x := by
  refine sum_bij (fun x _ => d * x) (fun _ hx => mem_filter.mpr
    ⟨(mem_slice hd).mp hx, dvd_mul_right _ _⟩) ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ he
    exact mul_left_cancel₀ (by positivity : (d : ℤ) ≠ 0) he
  intro y hy
  obtain ⟨hy, x, rfl⟩ := mem_filter.mp hy
  exact ⟨x, (mem_slice hd).mpr hy, rfl⟩

theorem slice_card (hd : 0 < d) (I : Finset ℤ) :
    (slice d I).card = (I.filter fun x => (d : ℤ) ∣ x).card := by
  simpa using slice_sum hd I (fun _ => 1 : ℤ → ℕ)

theorem slice_mono (hd : 0 < d) (h : I ⊆ J) : slice d I ⊆ slice d J :=
  fun _ hx => (mem_slice hd).mpr (h ((mem_slice hd).mp hx))

theorem slice_mul {e : ℕ} (hd : 0 < d) (he : 0 < e) (I : Finset ℤ) :
    slice e (slice d I) = slice (d * e) I := by
  ext x
  rw [mem_slice he, mem_slice hd, mem_slice (Nat.mul_pos hd he), Nat.cast_mul, mul_assoc]

theorem slice_Ioc (hd : 0 < d) (x y : ℤ) :
    slice d (Ioc x y) = Ioc (x / d) (y / d) := by
  have hp : (0 : ℤ) < d := by positivity
  ext u
  rw [mem_slice hd, mem_Ioc, mem_Ioc, Int.ediv_lt_iff_lt_mul hp, Int.le_ediv_iff_mul_le hp, mul_comm u]

theorem Interval.pull (hI : Interval I) (hd : 0 < d) : Interval (slice d I) := by
  obtain ⟨x, y, h, rfl⟩ := hI
  exact ⟨_, _, Int.ediv_le_ediv (by positivity : (0 : ℤ) < d) h, slice_Ioc hd x y⟩

theorem slice_initial (hd : 0 < d) (K : ℕ) : slice d (initial K) = initial (K / d) := by
  have he (N : ℕ) : initial N = Ioc (0 : ℤ) N := by
    ext t; rw [mem_initial, mem_Ioc]; omega
  rw [he, he, slice_Ioc hd, Int.zero_ediv, Int.natCast_ediv]

theorem slice_approx (hI : Interval I) (hd : 0 < d) :
    |((slice d I).card : ℝ) - I.card / (d : ℝ)| ≤ 1 := by
  obtain ⟨x, y, hxy, rfl⟩ := hI
  have hp : (0 : ℤ) < d := by positivity
  have hv : 0 < (d : ℝ) := by positivity
  have he (x y : ℤ) (h : x ≤ y) : ((Ioc x y).card : ℝ) = y - (x : ℝ) := by
    rw [Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h), Int.cast_sub]
  rw [slice_Ioc hd, he _ _ (Int.ediv_le_ediv hp hxy), he _ _ hxy,
    ← mul_le_mul_iff_left₀ hv]
  have h (u : ℤ) : ((u / d : ℤ) : ℝ) * d ≤ u ∧ (u : ℝ) < ((u / d : ℤ) : ℝ) * d + d := by
    have h1 := Int.emod_add_mul_ediv u d
    have h2 := Int.emod_nonneg u hp.ne'
    have h3 := Int.emod_lt_of_pos u hp
    rw [mul_comm] at h1
    exact_mod_cast (show (u / d : ℤ) * d ≤ u ∧ u < (u / d : ℤ) * d + d by omega)
  rw [← abs_of_pos hv, ← abs_mul, abs_of_pos hv, sub_mul, div_mul_cancel₀ _ hv.ne', abs_le]
  constructor <;> linarith [h x, h y]

theorem slice_le {M : ℕ} (hd : 0 < d) (hI : I ⊆ initial M) :
    ((slice d I).card : ℝ) ≤ (M : ℝ) / d := by
  have hh := card_le_card (slice_mono hd hI)
  rw [slice_initial hd, card_initial] at hh
  exact (Nat.cast_le.mpr hh).trans Nat.cast_div_le

/-- Total gcd cost, with the diagonal strata retained. -/
theorem gcd_cost (hq : 0 < q) (I : Finset ℤ) (D : ℕ)
    (h : ∀ d ∈ q.divisors, ((slice d I).card : ℝ) * d ≤ D) :
    ∑ r ∈ I, (common r q : ℝ) ≤ q.divisors.card * (D : ℝ) := by
  have he (r : ℤ) :
      (common r q : ℝ) ≤ ∑ d ∈ q.divisors, if (d : ℤ) ∣ r then (d : ℝ) else 0 := by
    have ht := single_le_sum (s := q.divisors)
      (f := fun d : ℕ => if (d : ℤ) ∣ r then (d : ℝ) else 0)
      (fun d _ => by split <;> positivity)
      (Nat.mem_divisors.mpr ⟨right_dvd r q, hq.ne'⟩)
    rwa [ite_eq_left (left_dvd r q)] at ht
  refine (sum_le_sum (fun r _ => he r)).trans ?_
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← slice_card (Nat.pos_of_mem_divisors hd)]
  exact h d hd

/-- The principal character with the nonunit terms removed. -/
def unitMass (q : ℕ) (I : Finset ℤ) : ℝ :=
  ((I.filter fun x => IsCoprime x (q : ℤ)).card : ℝ)

theorem unitMass_le (q : ℕ) (I : Finset ℤ) : unitMass q I ≤ I.card :=
  Nat.cast_le.mpr (card_filter_le _ _)

theorem unitMass_nn (q : ℕ) (I : Finset ℤ) : 0 ≤ unitMass q I := Nat.cast_nonneg _

theorem unitMass_formula (hq : 0 < q) (I : Finset ℤ) :
    unitMass q I = ∑ b ∈ q.divisors, mu b * (slice b I).card := by
  have he (x : ℤ) : (if IsCoprime x (q : ℤ) then (1 : ℝ) else 0) =
      ∑ b ∈ q.divisors, if (b : ℤ) ∣ x then mu b else 0 := by
    have hs := select hq (one_dvd q) x.natAbs
    simp only [Nat.div_one, one_mul, ← Int.natCast_dvd_natCast, Int.natCast_natAbs,
      dvd_abs] at hs
    simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm
      x.natAbs, eq_comm (a := 1)] using hs.symm
  rw [unitMass, ← sum_boole]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [← sum_filter, sum_const, nsmul_eq_mul, slice_card (Nat.pos_of_mem_divisors hb), mul_comm]

theorem unitMass_period {Q : ℕ} (hq : 0 < q) (hd : 0 < d) (hQ : 0 < Q) (hh : d * q ∣ Q) (hI : Interval I) :
    |unitMass q (slice d I) - (I.card : ℝ) / Q * unitMass q (slice d (initial Q))| ≤
      q.divisors.card := by
  rw [unitMass_formula hq, unitMass_formula hq, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show (q.divisors.card : ℝ) = ∑ _b ∈ q.divisors, (1 : ℝ) by simp]
  apply sum_le_sum
  intro b hb
  have hp := Nat.pos_of_mem_divisors hb
  have hbd := Nat.mul_pos hd hp
  have hdiv := (Nat.mul_dvd_mul_left d (Nat.dvd_of_mem_divisors hb)).trans hh
  rw [slice_mul hd hp, slice_mul hd hp, slice_initial hbd, card_initial,
    Nat.cast_div_charZero hdiv, mul_left_comm ((I.card : ℝ) / Q) (mu b),
    div_mul_div_cancel₀ (by positivity : (Q : ℝ) ≠ 0), ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mu_le b)).trans (slice_approx hI hbd)

end BeyondBox.MultiplierMoment
