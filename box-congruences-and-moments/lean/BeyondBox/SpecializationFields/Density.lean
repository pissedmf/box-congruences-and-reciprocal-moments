module

public import BeyondBox.SpecializationFields.Power
public import BeyondBox.SpecializationFields.Pairs
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Denominators for the density problem
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical Topology

namespace BeyondBox.SpecializationFields

variable {f g : ℝ → ℝ} {a b c e m B : ℝ}

/-- The regular-action threshold follows just from g ≥ 2. -/
theorem strict_threshold (hm : 0 < m) (hb : 2 * m < B) : 2 / B < 1 / m := by
  have hB : 0 < B := by linarith
  exact (div_lt_div_iff₀ hB hm).mpr (by linarith)

theorem index_threshold (hm : 0 < m) (ho : 1 < b) :
    1 / m < 1 / (m * (1 - 1 / b)) := by
  have hb : 0 < b := by linarith
  have hh : 0 < 1 - 1 / b := sub_pos.mpr ((div_lt_one hb).mpr ho)
  exact one_div_lt_one_div_of_lt (mul_pos hm hh)
    (mul_lt_of_lt_one_right hm (sub_lt_self _ (by positivity)))

theorem malle_threshold (hm : 0 < m) (hp : 1 < b) :
    1 / m < 1 / m * (b / (b-1)) := by
  exact lt_mul_of_one_lt_right (by positivity)
    ((one_lt_div (by linarith : 0 < b-1)).mpr (by linarith))

/-- Alberts, Corollary 1.7, gives this form for a nontrivial abelian normal
subgroup once a G-extension exists. The logarithmic exponent counts orbits
minus one and is nonnegative. -/
theorem lower_of_log_factor (hb : 0 ≤ b)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * X ^ a * (log X) ^ b ≤ g X) :
    Lower g a := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (exp 1)] with X hx hX
  have hpos := (exp_pos 1).trans_le hX
  have hl : 1 ≤ log X := (le_log_iff_exp_le hpos).mpr hX
  exact (le_mul_of_one_le_right (by positivity) (one_le_rpow hl hb)).trans hx

/-- Passing from the subfield discriminant to a larger discriminant,
allowing a bounded number of subfields per closure. -/
theorem lower_reindex {C D : ℝ} (hf : Lower f a) (hc : 0 < C) (hd : 0 < D)
    (hb : 0 < b) (h : ∀ᶠ y : ℝ in atTop, f y ≤ D * g (C * y ^ b)) :
    Lower g (a / b) := by
  obtain ⟨c,hc',hu⟩ := hf
  let y := fun X : ℝ => (X/C) ^ (1/b)
  have ht : Tendsto y atTop atTop := by
    apply (tendsto_rpow_atTop (one_div_pos.mpr hb)).comp
    apply tendsto_atTop.2
    intro u
    filter_upwards [eventually_ge_atTop (u*C)] with X hx
    exact (le_div_iff₀ hc).mpr hx
  refine ⟨c / (C ^ (a/b) * D),by positivity,?_⟩
  filter_upwards [ht.eventually hu,ht.eventually h,eventually_gt_atTop (0:ℝ)] with X hl hr hx
  have he : C * y X ^ b = X := by
    unfold y
    rw [← rpow_mul (by positivity : 0 ≤ X/C),one_div,inv_mul_cancel₀ hb.ne',
      rpow_one, mul_div_cancel₀ _ hc.ne']
  rw [he] at hr
  have hy : y X ^ a = X ^ (a / b) / C ^ (a / b) := by
    unfold y
    rw [← rpow_mul (by positivity : 0 ≤ X/C), show 1/b*a = a/b by ring,
      div_rpow hx.le hc.le]
  rw [hy] at hl
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [show D * (c / (C ^ (a/b) * D) * X ^ (a/b)) = c * (X ^ (a/b) / C ^ (a/b))
    by field_simp]
  exact hl.trans hr

/-- Local comparison for the normal closure. The fixed integer Z absorbs
the finitely many wild primes. At all other primes the transposition index
in the regular action is m/2 for a squarefree-discriminant subfield. -/
theorem closure_discriminant {u v M Z : ℕ} (hu : 0 < u) (hv : 0 < v) (hz : 0 < Z)
    (tame : ∀ p : ℕ, p.Prime → ¬p ∣ Z → 2 * v.factorization p ≤ M * u.factorization p)
    (wild : ∀ p : ℕ, p.Prime → p ∣ Z → 2 * v.factorization p ≤ Z.factorization p)
    {Y : ℝ} (hY : (u : ℝ) ≤ Y) :
    (v : ℝ) ≤ Z * Y ^ ((M : ℝ)/2) := by
  have hd : v ^ 2 ∣ Z * u ^ M := by
    apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
    intro p hp
    rw [Nat.factorization_mul hz.ne' (pow_ne_zero _ hu.ne'), Nat.factorization_pow,
      Nat.factorization_pow, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    by_cases hh : p ∣ Z
    · exact (wild p hp hh).trans (Nat.le_add_right _ _)
    exact (tame p hp hh).trans (Nat.le_add_left _ _)
  have hy : 0 < Y := (Nat.cast_pos.mpr hu).trans_le hY
  have hZ : (1:ℝ) ≤ Z := Nat.one_le_cast.mpr hz
  have h : (v : ℝ) ^ 2 ≤ ((Z : ℝ) * Y ^ ((M : ℝ)/2)) ^ 2 := by
    have he : (Y ^ ((M : ℝ)/2)) ^ 2 = Y ^ M := by
      rw [← rpow_mul_natCast hy.le, show (M : ℝ)/2 * ((2:ℕ) : ℝ) = M by push_cast; ring,
        rpow_natCast]
    rw [mul_pow,he]
    refine le_trans (by exact_mod_cast Nat.le_of_dvd (by positivity) hd :
      (v : ℝ) ^ 2 ≤ Z * (u : ℝ) ^ M) ?_
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hY _) (by positivity) (by positivity)
    nlinarith
  have hh : 0 ≤ (Z : ℝ) * Y ^ ((M : ℝ)/2) := by positivity
  nlinarith only [h,hh]

theorem symmetric_denominator {α β : Type*} (S : ℝ → Finset α) (T : ℝ → Finset β)
    (closure : α → β) {U : ℕ} (hu : 0 < U) (hU : BoundedFibres closure U)
    {n M Z : ℕ} (hm : 0 < M) (hz : 0 < Z)
    (bsw : Lower (fun Y => (S Y).card) (1/2 + 1/((n : ℝ)-1)))
    (maps : ∀ᶠ Y : ℝ in atTop, ∀ k ∈ S Y, closure k ∈ T (Z * Y ^ ((M : ℝ)/2))) :
    Lower (fun X => (T X).card) ((1 + 2/((n : ℝ)-1)) / M) := by
  rw [show (1 + 2/((n : ℝ)-1)) / M = (1/2 + 1/((n : ℝ)-1)) / ((M : ℝ)/2) by ring]
  apply lower_reindex bsw (Nat.cast_pos.mpr hz) (Nat.cast_pos.mpr hu) (by positivity)
  filter_upwards [maps] with Y hY
  have hS : (S Y).image closure ⊆ T (Z * Y ^ ((M : ℝ)/2)) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact hY k hk
  have hc : (S Y).card ≤ U * ((S Y).image closure).card := by
    rw [← fibre_sum (S Y) closure]
    exact (sum_le_card_nsmul _ _ _ fun k _ => hU.card (S Y) k).trans
      (by rw [smul_eq_mul,mul_comm])
  exact_mod_cast hc.trans (Nat.mul_le_mul_left U (card_le_card hS))

theorem symmetric_threshold (hm : 0 < m) (hn : 1 < b) :
    1 / m < (1 + 2 / (b - 1)) / m :=
  div_lt_div_of_pos_right (lt_add_of_pos_right _ (div_pos (by norm_num) (sub_pos.mpr hn))) hm

/-- König--Legrand Question 1.1, with the total extension count explicit.
The numerator and denominator are indexed by the same discriminant X. -/
theorem proportion {κ : Type*} {S : ℝ → Finset κ} (hc : 0 ≤ c)
    (hs : Expansion (fun X => (S X).card) c a e) (he : e ≤ a)
    (hg : Lower g b) (hb : a < b) :
    Upper (fun X => (S X).card / g X) (-(b-a)) ∧
      Tendsto (fun X => (S X).card / g X) atTop (𝓝 0) :=
  density (hs.upper he hc) hg (Eventually.of_forall fun _ => Nat.cast_nonneg _) hb

/-- A second realization at a strictly lower genus supplies the denominator. -/
theorem lower_genus {κ : Type*} {S : ℝ → Finset κ}
    (hc : 0 < c) (h : Expansion (fun X => (S X).card) c a e) (he : e < a)
    (incl : ∀ᶠ X : ℝ in atTop, ((S X).card : ℝ) ≤ g X) : Lower g a :=
  (h.lower he hc).mono incl

theorem genus_comparison {g₁ g₂ : ℝ} (hm : 0 < m) (h₁ : 2 ≤ g₁) (h₂ : g₁ < g₂) :
    2 / (2*m + 2*g₂ - 2) < 2 / (2*m + 2*g₁ - 2) :=
  div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

end BeyondBox.SpecializationFields
