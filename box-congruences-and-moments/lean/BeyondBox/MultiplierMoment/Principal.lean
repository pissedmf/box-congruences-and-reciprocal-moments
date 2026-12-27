module

public import BeyondBox.MultiplierMoment.Average

/-!
# Exact principal terms and comparison with complete periods
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs.Hyperbola
open scoped ComplexConjugate

variable {q f d : ℕ} {I J : Finset ℤ} {r : ℤ} {T : ℝ}

def avgSingle (q : ℕ) (I J : Finset ℤ) (r : ℤ) : ℝ :=
  (∑ a ∈ units q, single q a I J r) / q.totient

theorem one_character (q : ℕ) (x : ℤ) :
    (1 : DirichletCharacter ℂ q) (x : ZMod q) = if IsCoprime x (q : ℤ) then 1 else 0 := by
  by_cases h : IsCoprime x (q : ℤ)
  · rw [ite_eq_left h]
    exact MulChar.one_apply ((ZMod.isUnit_intCast_iff_isCoprime x q).mpr h.symm)
  rw [ite_eq_right h]
  exact (DirichletCharacter.apply_eq_zero_iff _ _).mpr h

theorem one_sum (q : ℕ) (I : Finset ℤ) :
    S (1 : DirichletCharacter ℂ q) I = (unitMass q I : ℂ) := by
  simp only [S, unitMass, one_character, sum_boole, Complex.ofReal_natCast]

def density (f : ℕ) (b : ℕ) (I J : Finset ℤ) :=
  (if IsCoprime (b : ℤ) (f : ℤ) then (1 : ℝ) else 0) * unitMass f I * unitMass f J / f.totient

theorem principal [NeZero q] (hf : f ∣ q) (hr : IsCoprime r (f : ℤ)) (b : ℕ) (I J : Finset ℤ) :
    (∑ a ∈ units q, single f ((a : ℤ) * b) I J r) = q.totient * density f b I J := by
  have : NeZero f := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hf⟩
  have hp := Nat.totient_pos.mpr (NeZero.pos f)
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (show (f.totient : ℂ) ≠ 0 by positivity)
  rw [Complex.ofReal_sum, mul_sum]
  simp_rw [single_character _ _ _ hr, Int.cast_mul, map_mul, Int.cast_natCast]
  rw [sum_comm]
  have he (χ : DirichletCharacter ℂ f) :
      (∑ a ∈ units q, χ (a : ZMod f) * χ (b : ZMod f) *
        (S χ I * S χ J * conj (χ (r : ZMod f)))) =
      (if χ = 1 then (q.totient : ℂ) else 0) * χ (b : ZMod f) *
        (S χ I * S χ J * conj (χ (r : ZMod f))) := by
    rw [← char_avg hf, sum_mul, sum_mul]
  simp only [he, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, one_sum,
    one_character _ r, ite_eq_left hr, map_one, mul_one]
  have hb := one_character f b
  rw [Int.cast_natCast] at hb
  rw [hb, density]
  push_cast
  split <;> field_simp <;> simp

theorem avg_pieces [NeZero q] (hd : d = common r q) (I J : Finset ℤ) :
    avgSingle q I J r =
      ∑ j ∈ d.divisors, ∑ b ∈ (d / j).divisors,
        mu b * density (q / d) b (slice (j * b) I) (slice (d / j) J) := by
  have hq := NeZero.pos q
  have hφ := Nat.totient_pos.mpr hq
  have hf : q / d ∣ q := Nat.div_dvd_of_dvd (hd.symm ▸ right_dvd r q)
  rw [avgSingle, div_eq_iff (by positivity : (q.totient : ℝ) ≠ 0)]
  rw [sum_congr rfl (fun a ha => single_pieces (unit_rep ha) hq hd I J)]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum, principal hf (reduced_unit hq hd)]
  ring

theorem slice_mass_bound (q : ℕ) (I : Finset ℤ) (hd : 0 < d) :
    unitMass q (slice d I) ≤ I.card := by
  refine (unitMass_le _ _).trans ?_
  rw [slice_card hd]
  exact Nat.cast_le.mpr (card_filter_le _ _)

private theorem density_error (hq : 0 < q) (hf : 0 < f) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huf : u * f ∣ q) (hvf : v * f ∣ q) (hI : Interval I) (hJ : Interval J) (b : ℕ) :
    |density f b (slice u I) (slice v J) - (I.card : ℝ) / q * (J.card / (q : ℝ)) *
      density f b (slice u (initial q)) (slice v (initial q))| ≤
      f.divisors.card * ((I.card : ℝ) + J.card) / f.totient := by
  let X := (I.card : ℝ) / q * unitMass f (slice u (initial q))
  let Y := (J.card : ℝ) / q * unitMass f (slice v (initial q))
  let x := unitMass f (slice u I)
  let y := unitMass f (slice v J)
  have hxp : 0 ≤ X := mul_nonneg (by positivity) (unitMass_nn _ _)
  have hyp : 0 ≤ y := unitMass_nn _ _
  have hxu : X ≤ I.card := by
    have h := slice_mass_bound f (initial q) hu
    rw [card_initial] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (I.card : ℝ) / q)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have hh : |x * y - X * Y| ≤ f.divisors.card * ((I.card : ℝ) + J.card) := by
    rw [show x * y - X * Y = (x - X) * y + X * (y - Y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hyp, abs_of_nonneg hxp]
    exact (add_le_add (mul_le_mul (unitMass_period hf hu hq huf hI) (slice_mass_bound f J hv)
      hyp (by positivity)) (mul_le_mul hxu (unitMass_period hf hv hq hvf hJ)
        (abs_nonneg _) (by positivity))).trans_eq (by ring)
  unfold density
  split
  · refine le_trans ?_ (div_le_div_of_nonneg_right hh (Nat.cast_nonneg f.totient))
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) f.totient), ← abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) f.totient)]
    unfold x y X Y
    exact le_of_eq (congrArg (abs : ℝ → ℝ) (by ring))
  simp only [zero_mul, zero_div, mul_zero, sub_zero, abs_zero]
  positivity

private theorem mass_quotient {u : ℕ} (hT : Cost q T) (hq : 0 < q)
    (hd : d ∣ q) (hu : u ∣ d) : u * (q / d) ∣ q ∧
      ((q / d).divisors.card : ℝ) / (q / d).totient ≤ T ^ 2 * d / q := by
  have hp := quotient_pos hq hd
  have hφ := Nat.totient_pos.mpr hp
  have hh := hT.tau _ (Nat.div_le_self q d)
  have he := totient_lower hh hp
  have ht := hT.pos
  have eq : (d : ℝ) * ((q / d : ℕ) : ℝ) = q := by exact_mod_cast Nat.mul_div_cancel' hd
  refine ⟨?_, ?_⟩
  · exact (Nat.mul_dvd_mul_right hu (q / d)).trans (dvd_of_eq (Nat.mul_div_cancel' hd))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (d : ℝ) * ((q / d).divisors.card * ((q / d : ℕ) : ℝ)) := by rw [← mul_assoc, mul_comm (d : ℝ), mul_assoc, eq]
    _ ≤ (d : ℝ) * (T * (T * ((q / d).totient : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hh he (by positivity) ht.le) (by positivity)
    _ = _ := by ring

theorem avgSingle_error [NeZero q] (hT : Cost q T) (hI : Interval I) (hJ : Interval J) (r : ℤ) :
    |avgSingle q I J r - (I.card : ℝ) / q * (J.card / (q : ℝ)) *
      avgSingle q (initial q) (initial q) r| ≤
      T ^ 4 * ((I.card : ℝ) + J.card) / q * common r q := by
  have hq := NeZero.pos q
  let d := common r q
  have hd : d ∣ q := right_dvd r q
  have hp := Nat.pos_of_dvd_of_pos hd hq
  have hf := quotient_pos hq hd
  have ht := hT.pos
  let E := T ^ 2 * d / q * ((I.card : ℝ) + J.card)
  have he : 0 ≤ E := by unfold E; positivity
  rw [avg_pieces (d := d) rfl, avg_pieces (d := d) rfl, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => T * E) (fun j hj => ?_)).trans ?_
  · have hjd := Nat.dvd_of_mem_divisors hj
    have h1 := Nat.pos_of_mem_divisors hj
    have h2 := quotient_pos hp hjd
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => E) (fun b hb => ?_)).trans ?_
    · have h3 := Nat.pos_of_mem_divisors hb
      have h4 : j * b ∣ d := (Nat.mul_dvd_mul_left j (Nat.dvd_of_mem_divisors hb)).trans
        (dvd_of_eq (Nat.mul_div_cancel' hjd))
      obtain ⟨hu, hq'⟩ := mass_quotient hT hq hd h4
      have hv := (mass_quotient hT hq hd (Nat.div_dvd_of_dvd hjd)).1
      rw [mul_left_comm _ (mu b), ← mul_sub, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (mu_le b)).trans ?_
      refine (density_error hq hf (Nat.mul_pos h1 h3) h2 hu hv hI hJ b).trans ?_
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hq' (by positivity)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hT.tau _ ((Nat.div_le_self d j).trans (Nat.le_of_dvd hq hd))) he
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hT.tau _ (Nat.le_of_dvd hq hd))
    (mul_nonneg ht.le he)).trans_eq ?_
  unfold E d
  ring

end BeyondBox.MultiplierMoment
