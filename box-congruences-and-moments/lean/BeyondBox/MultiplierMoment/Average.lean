module

public import BeyondBox.MultiplierMoment.Partitions

/-!
# Complete unit averages and Parseval for an imprimitive level
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open DirichletCharacter
open scoped ComplexConjugate

variable {q f : ℕ}

@[simp] theorem units_card (q : ℕ) : (units q).card = q.totient :=
  (Nat.totient_eq_card_coprime q).symm

theorem unit_rep {a : ℕ} (ha : a ∈ units q) : IsCoprime (a : ℤ) (q : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (mem_filter.mp ha).2.symm

theorem char_avg [NeZero q] (hf : f ∣ q) (χ : DirichletCharacter ℂ f) :
    ∑ a ∈ units q, χ (a : ZMod f) = if χ = 1 then (q.totient : ℂ) else 0 := by
  have he : ∑ a ∈ units q, χ (a : ZMod f) =
      ∑ x : ZMod q, changeLevel hf χ x := by
    rw [← range_zmod]
    refine Eq.trans ?_ (sum_subset (filter_subset (Nat.Coprime q ·) (range q)) ?_)
    · refine sum_congr rfl fun a ha => ?_
      simpa using (χ.changeLevel_eq_cast_of_dvd' hf (unit_rep ha)).symm
    intro a ha hu
    have hn : ¬IsCoprime (a : ℤ) (q : ℤ) :=
      fun h => hu (mem_filter.mpr ⟨ha, (Nat.isCoprime_iff_coprime.mp h).symm⟩)
    simpa using ((changeLevel hf χ).apply_eq_zero_iff (a : ℤ)).mpr hn
  by_cases h : χ = 1
  · rw [ite_eq_left h]
    have hh (a) (ha : a ∈ units q) : χ (a : ZMod f) = 1 := by
      have hx := (unit_rep ha).of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hf)
      have hu := (ZMod.isUnit_iff_coprime a f).mpr (Nat.isCoprime_iff_coprime.mp hx)
      exact h.symm ▸ MulChar.one_apply hu
    rw [sum_congr rfl hh, sum_const, units_card, nsmul_eq_mul, mul_one]
  rw [ite_eq_right h, he]
  exact MulChar.sum_eq_zero_of_ne_one (mt (changeLevel_eq_one_iff hf).mp h)

theorem char_cross [NeZero q] (hf : f ∣ q) (χ ψ : DirichletCharacter ℂ f) :
    ∑ a ∈ units q, χ (a : ZMod f) * conj (ψ (a : ZMod f)) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
  simp_rw [starRingEnd_apply, MulChar.star_apply', ← MulChar.mul_apply]
  rw [char_avg hf]
  simp only [mul_inv_eq_one]

/-- At any divisor level, the character expansion has an exact second moment. -/
theorem char_parseval [NeZero q] (hf : f ∣ q) (C : DirichletCharacter ℂ f → ℂ) :
    ∑ a ∈ units q, ‖∑ χ : DirichletCharacter ℂ f, χ (a : ZMod f) * C χ‖ ^ 2 =
      (q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ f, ‖C χ‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have he (z : ℂ) : (‖z‖ : ℂ)^2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [he, map_sum, map_mul]
  have expand (a : ℕ) :
      (∑ χ : DirichletCharacter ℂ f, χ (a : ZMod f) * C χ) *
        (∑ ψ : DirichletCharacter ℂ f, conj (ψ (a : ZMod f)) * conj (C ψ)) =
      ∑ χ : DirichletCharacter ℂ f, ∑ ψ : DirichletCharacter ℂ f,
        χ (a : ZMod f) * C χ * (conj (ψ (a : ZMod f)) * conj (C ψ)) := by
    rw [sum_mul]
    exact sum_congr rfl fun χ _ => mul_sum _ _ _
  simp_rw [expand]
  rw [sum_comm (s := units q), mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  rw [sum_comm (s := units q)]
  have hh (ψ : DirichletCharacter ℂ f) :
      (∑ a ∈ units q, χ (a : ZMod f) * C χ * (conj (ψ (a : ZMod f)) * conj (C ψ))) =
        (if χ = ψ then (q.totient : ℂ) else 0) * (C χ * conj (C ψ)) := by
    rw [← char_cross hf, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  simp only [hh, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem single_character [NeZero q] (a : ℤ) (I J : Finset ℤ) {r : ℤ}
    (hr : IsCoprime r (q : ℤ)) :
    (q.totient : ℂ) * single q a I J r =
      ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) *
        (S χ I * S χ J * conj (χ (r : ZMod q))) := by
  unfold single
  push_cast
  have hh (χ : DirichletCharacter ℂ q) :
      χ (a : ZMod q) * (S χ I * S χ J * conj (χ (r : ZMod q))) =
        ∑ u ∈ I, ∑ v ∈ J, χ ((a * u * v : ℤ) : ZMod q) * conj (χ (r : ZMod q)) := by
    simp only [S, sum_mul, mul_sum, Int.cast_mul, map_mul, mul_assoc]
    rw [sum_comm (s := J)]
  simp_rw [hh]
  rw [sum_comm (t := I), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (t := J), mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [char_pair hr]
  split <;> simp

end BeyondBox.MultiplierMoment
