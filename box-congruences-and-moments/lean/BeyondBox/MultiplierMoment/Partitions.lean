module

public import BeyondBox.MultiplierMoment.Intervals
public import BeyondBox.MultiplierMoment.Arithmetic

/-!
# Gcd layers and the two-variable reduction to a unit target
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs.Hyperbola

variable {a r : ℤ} {d b j q : ℕ}

theorem range_zmod [NeZero q] {R : Type*} [AddCommMonoid R] (g : ZMod q → R) :
    ∑ n ∈ range q, g n = ∑ x : ZMod q, g x := by
  refine sum_bij (fun n _ => (n : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro x hx y hy he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hx), ZMod.val_natCast_of_lt (mem_range.mp hy)]
      using congrArg ZMod.val he
  exact fun x _ => ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

def single (q : ℕ) (a : ℤ) (I J : Finset ℤ) (r : ℤ) : ℝ :=
  ∑ u ∈ I, ∑ v ∈ J, if a * u * v ≡ r [ZMOD q] then 1 else 0

theorem sum_single (q : ℕ) (a : ℤ) (I J L : Finset ℤ) :
    (F q a I J L : ℝ) = ∑ r ∈ L, single q a I J r := by
  rw [F, ← sum_boole]
  simp only [sum_product, single]
  rw [sum_comm (s := L) (t := I)]
  simp_rw [sum_comm (s := L) (t := J)]

theorem int_abs_dvd (x : ℤ) (b : ℕ) :
    b ∣ x.natAbs ↔ (b : ℤ) ∣ x := by
  rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs]

private theorem inclusion (ha : IsCoprime a (q : ℤ)) (hq : 0 < q)
    (hd : d = common r q) (u v : ℤ) :
    (if a * u * v ≡ r [ZMOD q] then (1 : ℝ) else 0) =
      ∑ j ∈ d.divisors, ∑ b ∈ (d / j).divisors,
        if ((j * b : ℕ) : ℤ) ∣ u ∧ ((d / j : ℕ) : ℤ) ∣ v then
          (if a * u * v ≡ r [ZMOD q] then mu b else 0) else 0 := by
  by_cases he : a * u * v ≡ r [ZMOD q]
  · have h1 : (d : ℤ) ∣ q := Int.natCast_dvd_natCast.mpr (hd.symm ▸ right_dvd _ _)
    have h2 : (d : ℤ) ∣ r := hd.symm ▸ left_dvd _ _
    have hx : (d : ℤ) ∣ u * v := by
      refine (ha.of_isCoprime_of_dvd_right h1).symm.dvd_of_dvd_mul_left ?_
      rw [← mul_assoc]
      exact (Int.ModEq.of_dvd h1 he).dvd_iff.mpr h2
    have hd' := partition (hd.symm ▸ common_pos r hq : 0 < d)
      (show d ∣ u.natAbs * v.natAbs by rw [← Int.natAbs_mul, int_abs_dvd]; exact hx)
    simpa only [inPart, int_abs_dvd, he, ite_true] using hd'.symm
  simp [he]

private theorem change_scale (hd : d = common r q) (hq : 0 < q) (hj : j ∣ d)
    (u v : ℤ) (a : ℤ) (b : ℕ) :
    a * (((j * b : ℕ) : ℤ) * u) * (((d / j : ℕ) : ℤ) * v) ≡ r [ZMOD q] ↔
      (a * b) * u * v ≡ r / d [ZMOD ((q / d : ℕ) : ℤ)] := by
  have hp : 0 < d := hd.symm ▸ common_pos r hq
  have he : (j : ℤ) * ((d / j : ℕ) : ℤ) = d := by exact_mod_cast Nat.mul_div_cancel' hj
  have hf : (d : ℤ) * ((q / d : ℕ) : ℤ) = q := by
    exact_mod_cast Nat.mul_div_cancel' (hd.symm ▸ right_dvd r q : d ∣ q)
  have hr : (d : ℤ) ∣ r := hd.symm ▸ left_dvd r q
  have hx : a * (((j * b : ℕ) : ℤ) * u) * (((d / j : ℕ) : ℤ) * v) = d * ((a * b) * u * v) := by
    rw [Nat.cast_mul]
    linear_combination a * b * u * v * he
  have hc := Int.ModEq.mul_left_cancel_iff' (m := ((q / d : ℕ) : ℤ))
    (a := a * b * u * v) (b := r / d) (by positivity : (d : ℤ) ≠ 0)
  rwa [hf, Int.mul_ediv_cancel' hr, ← hx] at hc

private theorem piece (hd : d = common r q) (hq : 0 < q) (hj : j ∣ d) (hb : 0 < b)
    (a : ℤ) (I J : Finset ℤ) :
    (∑ u ∈ I, ∑ v ∈ J,
      if ((j * b : ℕ) : ℤ) ∣ u ∧ ((d / j : ℕ) : ℤ) ∣ v then
        (if a * u * v ≡ r [ZMOD q] then mu b else 0) else 0) =
      mu b * single (q / d) (a * b) (slice (j * b) I) (slice (d / j) J) (r / d) := by
  have hp : 0 < d := hd.symm ▸ common_pos r hq
  have hpj := Nat.mul_pos (Nat.pos_of_dvd_of_pos hj hp) hb
  have hpv := quotient_pos hp hj
  let w (u v : ℤ) := if a * u * v ≡ r [ZMOD q] then mu b else 0
  have he : (∑ u ∈ I with ((j * b : ℕ) : ℤ) ∣ u,
      ∑ v ∈ J with ((d / j : ℕ) : ℤ) ∣ v, w u v) =
      mu b * single (q / d) (a * b) (slice (j * b) I) (slice (d / j) J) (r / d) := by
    rw [← slice_sum hpj, single, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← slice_sum hpv, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [w, change_scale hd hq hj, mul_ite, mul_one, mul_zero]
  rw [← he, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : ((j * b : ℕ) : ℤ) ∣ u
  · simp only [hu, true_and, ite_true, sum_filter, w]
  simp only [hu, false_and, ite_false, sum_const_zero]

/-- For each right side the count splits into unit-target problems. The signs are retained. -/
theorem single_pieces (ha : IsCoprime a (q : ℤ)) (hq : 0 < q) (hd : d = common r q)
    (I J : Finset ℤ) :
    single q a I J r =
      ∑ j ∈ d.divisors, ∑ b ∈ (d / j).divisors,
        mu b * single (q / d) (a * b) (slice (j * b) I) (slice (d / j) J) (r / d) := by
  unfold single
  simp_rw [inclusion ha hq hd]
  simp_rw [sum_comm (s := J) (t := d.divisors)]
  rw [sum_comm (s := I) (t := d.divisors)]
  refine sum_congr rfl fun j hj => ?_
  simp_rw [sum_comm (s := J) (t := (d / j).divisors)]
  rw [sum_comm (s := I) (t := (d / j).divisors)]
  exact sum_congr rfl fun b hb => piece hd hq (Nat.dvd_of_mem_divisors hj)
    (Nat.pos_of_mem_divisors hb) a I J

end BeyondBox.MultiplierMoment
