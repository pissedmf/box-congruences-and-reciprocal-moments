module

public import BeyondBox.MultiplierMoment.Completion
public import BeyondBox.MultiplierMoment.Normalized

/-!
# From primitive characters to every positive level
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open DirichletCharacter
open BeyondBox.Pairs.Hyperbola
open scoped ComplexConjugate

variable {q f B K : ℕ} {T : ℝ} {I J L : Finset ℤ}

theorem lift_sum (hq : 0 < q) (hf : f ∣ q) (χ : DirichletCharacter ℂ f) (I : Finset ℤ) :
    S (changeLevel hf χ) I =
      ∑ e ∈ q.divisors, (mu e : ℂ) * χ (e : ZMod f) * S χ (slice e I) := by
  have hh (x : ℤ) :
      (changeLevel hf χ) (x : ZMod q) =
        ∑ e ∈ q.divisors, if (e : ℤ) ∣ x then (mu e : ℂ) * χ (x : ZMod f) else 0 := by
    have hs := select hq (one_dvd q) x.natAbs
    simp only [Nat.div_one, one_mul, int_abs_dvd] at hs
    have he : (∑ e ∈ q.divisors, if (e : ℤ) ∣ x then mu e else 0) =
        if IsCoprime x (q : ℤ) then (1 : ℝ) else 0 := by
      simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast,
        Nat.gcd_comm x.natAbs, eq_comm (a := 1)] using hs
    rw [← sum_filter, ← sum_mul]
    rw [← sum_filter] at he
    have hc := congrArg Complex.ofReal he
    push_cast at hc
    rw [hc]
    split
    · rename_i h
      rw [Complex.ofReal_one, one_mul, changeLevel_eq_cast_of_dvd' _ _ h]
    rename_i h
    rw [Complex.ofReal_zero, zero_mul, (apply_eq_zero_iff _ _).mpr h]
  rw [S]
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_filter, ← slice_sum (Nat.pos_of_mem_divisors he), S, mul_sum]
  exact sum_congr rfl fun x _ => by rw [Int.cast_mul, Int.cast_natCast, map_mul, mul_assoc]

theorem lift_sq (hq : 0 < q) (hf : f ∣ q) (χ : DirichletCharacter ℂ f) (I : Finset ℤ) :
    ‖S (changeLevel hf χ) I‖ ^ 2 ≤
      (q.divisors.card : ℝ) * ∑ e ∈ q.divisors, ‖S χ (slice e I)‖ ^ 2 := by
  rw [lift_sum hq hf]
  refine (cs_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine sum_le_sum fun e _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (mu_le _)).trans (χ.norm_le_one _))

theorem lift_three (hq : 0 < q) (hf : f ∣ q) (χ : DirichletCharacter ℂ f) (I J L : Finset ℤ) :
    energy3 I J L (changeLevel hf χ) ≤
      (q.divisors.card : ℝ) ^ 3 *
        (∑ i ∈ q.divisors, ∑ j ∈ q.divisors, ∑ k ∈ q.divisors,
          energy3 (slice i I) (slice j J) (slice k L) χ) := by
  simp only [energy3, norm_mul, RCLike.norm_conj, mul_pow]
  refine (mul_le_mul (mul_le_mul (lift_sq hq hf χ I) (lift_sq hq hf χ J) (sq_nonneg _)
    (by positivity)) (lift_sq hq hf χ L) (sq_nonneg _) (by positivity)).trans_eq ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem sum_conductors [NeZero q] (I J L : Finset ℤ) :
    moment q I J L = ∑ f ∈ q.divisors with 1 < f,
      ∑ χ : DirichletCharacter ℂ q with χ.conductor = f, energy3 I J L χ := by
  rw [moment, ← sum_fiberwise_of_maps_to (g := fun χ : DirichletCharacter ℂ q => χ.conductor)
    (t := q.divisors.filter (1 < ·)) ?_]
  · refine sum_congr rfl fun f hf => ?_
    rw [filter_filter]
    refine sum_congr (filter_congr ?_) (fun _ _ => rfl)
    intro χ _
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    intro he
    have hv := (mem_filter.mp hf).2
    rw [he, conductor_one] at h
    omega
  intro χ h
  have hn := mt eq_one_iff_conductor_eq_one.mpr (mem_filter.mp h).2
  have hp := χ.conductor_ne_zero
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩, by omega⟩

theorem primitive_bij [NeZero q] (hf : f ∣ q) (I J L : Finset ℤ) :
    (∑ χ : DirichletCharacter ℂ q with χ.conductor = f, energy3 I J L χ) =
      ∑ ψ : DirichletCharacter ℂ f with ψ.IsPrimitive, energy3 I J L (changeLevel hf ψ) := by
  symm
  apply sum_bij (fun ψ _ => changeLevel hf ψ)
  · intro ψ h
    rw [mem_filter, conductor_changeLevel]
    exact ⟨mem_univ _, (mem_filter.mp h).2⟩
  · intro ψ _ ψ' _ h
    exact changeLevel_injective hf h
  · intro χ hχ
    have he := (mem_filter.mp hχ).2
    obtain ⟨_, ψ, he'⟩ := (mem_conductorSet_iff_conductor_dvd χ hf).mpr (dvd_of_eq he)
    refine ⟨ψ, mem_filter.mpr ⟨mem_univ _, ?_⟩, he'.symm⟩
    rw [he', conductor_changeLevel] at he
    exact he
  · intro _ _; rfl

/-- A level bound applicable also with translated targets and a different
primitive estimate. No arithmetic property of the range is used here. -/
theorem from_primitive [NeZero q] (hT : (q.divisors.card : ℝ) ≤ T) (I J L : Finset ℤ)
    {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ f ∈ q.divisors, 1 < f → ∀ i ∈ q.divisors, ∀ j ∈ q.divisors, ∀ k ∈ q.divisors,
      (∑ ψ : DirichletCharacter ℂ f with ψ.IsPrimitive,
        energy3 (slice i I) (slice j J) (slice k L) ψ) ≤ R) :
    moment q I J L ≤ T ^ 7 * R := by
  have hq := NeZero.pos q
  have ht := (Nat.cast_nonneg _).trans hT
  let S := q.divisors
  rw [sum_conductors]
  refine (sum_le_sum (g := fun _ => T ^ 6 * R) fun f hf => ?_).trans ?_
  · obtain ⟨hf, hf'⟩ := mem_filter.mp hf
    rw [primitive_bij (Nat.dvd_of_mem_divisors hf)]
    refine (sum_le_sum fun ψ _ => lift_three hq (Nat.dvd_of_mem_divisors hf) ψ I J L).trans ?_
    rw [← Finset.mul_sum, sum_comm]
    have he : (∑ i ∈ S, ∑ ψ : DirichletCharacter ℂ f with ψ.IsPrimitive,
        ∑ j ∈ S, ∑ k ∈ S, energy3 (slice i I) (slice j J) (slice k L) ψ) ≤
        (S.card : ℝ) ^ 3 * R := by
      rw [show (S.card : ℝ)^3 * R = ∑ _i ∈ S, ∑ _j ∈ S, ∑ _k ∈ S, R by
        simp only [sum_const, nsmul_eq_mul]; ring]
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [sum_comm]
      exact sum_le_sum fun k hk => h f hf hf' i hi j hj k hk
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (S.card : ℝ)^3)).trans ?_
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hT _) hr
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le _ _)).trans hT)
    (by positivity)).trans_eq ?_
  ring

theorem imprimitive [NeZero q] (hT : Cost B T) (hqB : q ≤ B) (hb : q * q * K < B)
    (hI : Interval I) (hJ : Interval J) (hL : L ⊆ initial K) :
    moment q I J L ≤ 128 * T ^ 12 * q * ((I.card : ℝ) * J.card * K + q * (K : ℝ) ^ 2) := by
  have ht := hT.pos
  let R := 128 * T ^ 5 * q * ((I.card : ℝ) * J.card * K + q * (K : ℝ) ^ 2)
  refine le_trans (from_primitive (hT.tau q hqB) I J L (by unfold R; positivity : 0 ≤ R) ?_)
    (le_of_eq (by unfold R; ring))
  intro f hf hf' i hi j hj k hk
  have : NeZero f := ⟨by omega⟩
  have he := Nat.le_of_dvd (NeZero.pos q) (Nat.dvd_of_mem_divisors hf)
  have him := Nat.pos_of_mem_divisors hi
  have hjm := Nat.pos_of_mem_divisors hj
  have hkm := Nat.pos_of_mem_divisors hk
  have hc : slice k L ⊆ initial K := by
    refine (slice_mono hkm hL).trans ?_
    rw [slice_initial hkm]
    intro x hx
    have := mem_initial.mp hx
    exact mem_initial.mpr ⟨this.1, this.2.trans (Nat.cast_le.mpr (Nat.div_le_self K k))⟩
  have hl : (slice i I).card ≤ I.card := by rw [slice_card him]; exact card_filter_le _ _
  have hr : (slice j J).card ≤ J.card := by rw [slice_card hjm]; exact card_filter_le _ _
  have hφ := (Nat.totient_le f).trans he
  refine (dual hT hf' (he.trans hqB)
    ((Nat.mul_le_mul_right K (Nat.mul_le_mul he he)).trans_lt hb)
    (hI.pull him) (hJ.pull hjm) hc).trans ?_
  unfold R
  gcongr

end BeyondBox.MultiplierMoment
