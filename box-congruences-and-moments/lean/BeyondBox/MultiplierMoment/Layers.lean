module

public import BeyondBox.MultiplierMoment.Principal
public import BeyondBox.MultiplierMoment.Normalized
public import BeyondBox.MultiplierMoment.Collision

/-!
# Gcd layers and their centred second moments
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs.Hyperbola
open DirichletCharacter
open scoped ComplexConjugate

variable {q d f : ℕ} {I J L : Finset ℤ} {a : ℤ}

def unitWindow (f : ℕ) (L : Finset ℤ) := L.filter fun z => IsCoprime z (f : ℤ)

theorem target_slice (hq : 0 < q) (hd : d ∣ q) (L : Finset ℤ) :
    slice d (L.filter fun r => common r q = d) = unitWindow (q / d) (slice d L) := by
  have hp := Nat.pos_of_dvd_of_pos hd hq
  ext x
  rw [mem_slice hp, mem_filter, unitWindow, mem_filter, mem_slice hp]
  refine and_congr_right fun _ => ?_
  have he : common (d * x) q = d * x.gcd ((q / d : ℕ) : ℤ) := by
    unfold common
    have hh : (q : ℤ) = d * ((q / d : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
    rw [hh, Int.gcd_mul_left, Int.natAbs_natCast]
  rw [he, Int.isCoprime_iff_gcd_eq_one]
  exact ⟨fun h => Nat.mul_left_cancel hp (h.trans (mul_one d).symm), fun h => by rw [h, mul_one]⟩

def layers (q : ℕ) (w : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ d ∈ q.divisors, ∑ j ∈ d.divisors, ∑ b ∈ (d / j).divisors, mu b * w d j b

theorem layer_identity (hq : 0 < q) (ha : IsCoprime a (q : ℤ)) (I J L : Finset ℤ) :
    (F q a I J L : ℝ) =
      layers q (fun d j b => F (q / d) (a * b) (slice (j * b) I) (slice (d / j) J)
        (unitWindow (q / d) (slice d L))) := by
  rw [sum_single, ← sum_fiberwise_of_maps_to (g := fun r => common r q) (t := q.divisors)
    (fun r _ => Nat.mem_divisors.mpr ⟨right_dvd r q, hq.ne'⟩), layers]
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  rw [sum_congr rfl (fun r hr => single_pieces ha hq (mem_filter.mp hr).2.symm I J),
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum, sum_single, ← target_slice hq (Nat.dvd_of_mem_divisors hd)]
  let Ld := L.filter fun r => common r q = d
  have hc (r) (hr : r ∈ Ld) : (d : ℤ) ∣ r := (mem_filter.mp hr).2 ▸ left_dvd r q
  have he : Ld.filter (fun r => (d : ℤ) ∣ r) = Ld := filter_true_of_mem hc
  congr 1
  have hh := slice_sum hp Ld (fun r =>
    single (q / d) (a * b) (slice (j * b) I) (slice (d / j) J) (r / d))
  simp only [Int.mul_ediv_cancel_left _ (by positivity : (d : ℤ) ≠ 0), he] at hh
  exact hh.symm

theorem S_unit (χ : DirichletCharacter ℂ f) (L : Finset ℤ) :
    S χ (unitWindow f L) = S χ L := by
  rw [S, S, unitWindow, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split
  · rfl
  rename_i h
  exact ((apply_eq_zero_iff _ _).mpr h).symm

def levelError (f : ℕ) (b : ℕ) (I J L : Finset ℤ) (a : ℕ) : ℝ :=
  (F f ((a:ℤ) * b) I J (unitWindow f L) : ℝ) - density f b I J * unitMass f L

private theorem level_full [NeZero f] (u : ℤ) (I J L : Finset ℤ) :
    (f.totient : ℂ) * (F f u I J (unitWindow f L) : ℂ) =
      ∑ χ : DirichletCharacter ℂ f, weight u I J L χ := by
  rw [← Complex.ofReal_natCast (F f u I J (unitWindow f L)), sum_single, Complex.ofReal_sum, mul_sum]
  rw [sum_congr rfl (fun (r : ℤ) (hr : r ∈ unitWindow f L) => single_character (q := f) (r := r) u I J (mem_filter.mp hr).2)]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  rw [weight, ← S_unit χ L, show S χ (unitWindow f L) =
    ∑ r ∈ unitWindow f L, χ (r : ZMod f) from rfl, map_sum, mul_sum]
  exact sum_congr rfl fun r _ => by ring

def factor (f : ℕ) (b : ℕ) (I J L : Finset ℤ) (χ : DirichletCharacter ℂ f) :=
  if χ = 1 then (0 : ℂ) else weight b I J L χ

theorem level_transform [NeZero f] (b : ℕ) (I J L : Finset ℤ) {a : ℕ}
    (ha : IsCoprime (a : ℤ) (f : ℤ)) :
    (f.totient : ℂ) * levelError f b I J L a =
      ∑ χ : DirichletCharacter ℂ f, χ (a : ZMod f) * factor f b I J L χ := by
  have hp := Nat.totient_pos.mpr (NeZero.pos f)
  have h1 : (f.totient : ℂ) * ((density f b I J * unitMass f L : ℝ) : ℂ) =
      weight ((a:ℤ) * b) I J L (1 : DirichletCharacter ℂ f) := by
    rw [weight, Int.cast_mul, map_mul, one_character _ (a : ℤ), ite_eq_left ha,
      one_character _ (b : ℤ), one_sum, one_sum, one_sum, Complex.conj_ofReal, density]
    push_cast
    split <;> field_simp <;> simp
  have hh (χ : DirichletCharacter ℂ f) :
      χ (a : ZMod f) * factor f b I J L χ =
        if χ = 1 then 0 else weight ((a:ℤ) * b) I J L χ := by
    simp only [factor, mul_ite, mul_zero, weight, Int.cast_mul, map_mul, Int.cast_natCast, mul_assoc]
  rw [levelError, Complex.ofReal_sub, mul_sub, h1, Complex.ofReal_natCast, level_full]
  simp_rw [hh]
  have hzero : weight ((a:ℤ) * b) I J L (1 : DirichletCharacter ℂ f) =
      ∑ χ : DirichletCharacter ℂ f, if χ = 1 then weight ((a:ℤ) * b) I J L χ else 0 := by simp
  rw [hzero, ← sum_sub_distrib]
  exact sum_congr rfl fun χ _ => by split <;> simp

theorem level_variance [NeZero q] (hf : f ∣ q) (b : ℕ) (I J L : Finset ℤ) :
    (∑ a ∈ units q, levelError f b I J L a ^ 2) ≤
      (q.totient : ℝ) * moment f I J L / (f.totient : ℝ) ^ 2 := by
  have : NeZero f := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hf⟩
  have hp := Nat.totient_pos.mpr (NeZero.pos f)
  rw [le_div_iff₀ (by positivity), mul_comm, mul_sum]
  have hh (a : ℕ) (h : a ∈ units q) :
      (f.totient : ℝ) ^ 2 * levelError f b I J L a ^ 2 =
        ‖∑ χ, χ (a : ZMod f) * factor f b I J L χ‖ ^ 2 := by
    rw [← level_transform b I J L
      ((unit_rep h).of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hf)),
      norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [sum_congr rfl hh, char_parseval hf]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [moment, sum_filter]
  apply sum_le_sum
  intro χ _
  by_cases h : χ = 1
  · simp [factor, h]
  rw [factor, ite_eq_right h, ite_eq_left h, energy3, weight]
  simp only [norm_mul, mul_assoc]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)) _

end BeyondBox.MultiplierMoment
