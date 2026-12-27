module

public import BeyondBox.GranvilleCount.Inversion
public import BoxMoments.Pairing.Orient

/-!
# From argument sets to a finite congruence sum
-/

@[expose] public section

noncomputable section

open Finset Filter ArithmeticFunction
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ArithmeticFunction.Moebius

variable {A : Type*} {B S : Finset A} {L : ℝ} {q : A → ℕ} {R : A → ℕ → Prop}

/-- Counts in a single progression problem. Multiplicity from signs is handled separately. -/
def cell (B : Finset A) (q : A → ℕ) (R : A → ℕ → Prop) (d k : ℕ) : ℝ :=
  (B.filter fun x ↦ R x d ∧ d*k ∣ q x).card

def box (L : ℝ) (C : ℕ → ℕ → ℝ) : ℝ :=
  ∑ d ∈ below L, ∑ k ∈ below L, (μ k : ℝ) * C d k

theorem box_cell :
    box L (cell B q R) = ∑ x ∈ B, weight L (q x) (R x) := by
  unfold box weight
  rw [sum_comm (s := B)]
  refine sum_congr rfl (fun d _ ↦ ?_)
  rw [sum_comm (s := B)]
  refine sum_congr rfl (fun k _ ↦ ?_)
  simp only [cell, ballot, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Error incurred on arbitrary finite sets. The trial predicate is unconstrained
away from the true square part. -/
theorem finite_error [DecidableEq A] (hq : ∀ x ∈ B, 0 < q x)
    (hs : ∀ x ∈ B, x ∈ S ↔ R x (q x)) :
    |(S.card : ℝ) - box L (cell B q R)| ≤ ((S \ B).card : ℝ) +
      ∑ x ∈ B with L < (q x : ℝ), (1 + ((q x).divisors.card : ℝ)^2) := by
  have hcard : (S.card : ℝ) = ((S \ B).card : ℝ) +
      ∑ x ∈ B, if x ∈ S then (1:ℝ) else 0 := by
    rw [sum_boole, filter_mem_eq_inter, inter_comm B S, ← Nat.cast_add]
    exact_mod_cast (card_sdiff_add_card_inter S B).symm
  rw [box_cell, hcard, add_sub_assoc, ← sum_sub_distrib, sum_filter]
  refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (by positivity)))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun x hx ↦ ?_))))
  by_cases hxS : x ∈ S <;> by_cases hlarge : L < (q x : ℝ) <;>
    simp only [hxS, hlarge, ite_true, ite_false]
  · exact (abs_sub _ _).trans (add_le_add (by simp) (weight_bound (hq x hx)))
  · rw [weight_exact (hq x hx) (not_lt.mp hlarge), ite_eq_left ((hs x hx).mp hxS)]
    simp
  · simpa using (weight_bound (L := L) (R := R x) (hq x hx)).trans
      (le_add_of_nonneg_left (zero_le_one : (0:ℝ) ≤ 1))
  · rw [weight_exact (hq x hx) (not_lt.mp hlarge), ite_eq_right (mt (hs x hx).mpr hxS)]
    simp

/-- The cost of all possible truncation errors per discarded argument
is subpolynomial throughout any fixed polynomial range. -/
theorem cost_le {D ε : ℝ} (hD : 0 < D) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ T ^ D →
      1 + (m.divisors.card : ℝ)^2 ≤ C * T ^ ε := by
  obtain ⟨C, hc, h⟩ := BoxMoments.Pairing.divisor_subpower
    (show 0 < ε / (2 * D) by positivity)
  refine ⟨1 + C^2, by positivity, fun T hT m hm hmt ↦ ?_⟩
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have h₁ := (h m hm).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hmt (show 0 ≤ ε / (2 * D) by positivity))
    (zero_le_one.trans hc))
  rw [← Real.rpow_mul ht.le] at h₁
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [mul_pow, ← Real.rpow_mul_natCast ht.le,
    show D * (ε / (2*D)) * (2:ℕ) = ε by push_cast; field_simp] at h₂
  rw [add_mul, one_mul]
  exact add_le_add (Real.one_le_rpow hT he.le) h₂

/-- Truncation bounds can be applied directly to arbitrary finite exceptional sets. -/
def Rare (j : ℕ) (P : ℝ → A → Prop) : Prop :=
  ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset A,
    (∀ x ∈ s, P T x) → (s.card : ℝ) ≤ C * T ^ ((j:ℝ) - κ)

variable {j : ℕ} {U V : ℝ → Finset A} {M : ℝ → ℝ}
  {test : ℝ → A → ℕ → Prop}

/-- Full finite inversion with a power-saving remainder (equation mob).
The two losses need not share an exponent. -/
theorem finite_inversion
    (hq : ∀ T, 1 ≤ T → ∀ x ∈ V T, 0 < q x)
    (hp : ∃ D : ℝ, 0 < D ∧ ∀ᶠ T in atTop, ∀ x ∈ V T, (q x : ℝ) ≤ T ^ D)
    (hs : ∀ T, 1 ≤ T → ∀ x ∈ V T, x ∈ U T ↔ test T x (q x))
    (hu : Rare j (fun T x ↦ x ∈ U T ∧ x ∉ V T))
    (hv : Rare j (fun T x ↦ x ∈ V T ∧ M T < (q x : ℝ))) :
    Close j (fun T ↦ (U T).card) (fun T ↦ box (M T) (cell (V T) q (test T))) := by
  obtain ⟨D, hD, hp⟩ := hp
  obtain ⟨a, E, ha, hE, hu⟩ := hu
  obtain ⟨b, F, hb, hF, hv⟩ := hv
  obtain ⟨C, hC, hc⟩ := cost_le hD (half_pos hb)
  refine ⟨min a (b/2), E + F*C, lt_min ha (half_pos hb), by positivity, ?_⟩
  filter_upwards [hp, eventually_ge_atTop (1:ℝ)] with T hp hT
  have ht : 0 < T := zero_lt_one.trans_le hT
  let s := (V T).filter fun x ↦ M T < (q x : ℝ)
  have h₁ := hu T hT (U T \ V T) (fun _ hx ↦ mem_sdiff.mp hx)
  have h₂ := hv T hT s (fun _ hx ↦ mem_filter.mp hx)
  rw [add_mul]
  refine (finite_error (L := M T) (hq T hT) (hs T hT)).trans (add_le_add (h₁.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT
      (sub_le_sub_left (min_le_left _ _) _)) hE.le
  · refine (sum_le_card_nsmul s _ (C * T ^ (b/2))
      (fun x hx ↦ hc T hT _ (hq T hT x (mem_filter.mp hx).1) (hp x (mem_filter.mp hx).1))).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add ht, show (j:ℝ) - b + b/2 = j - b/2 by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT
      (sub_le_sub_left (min_le_right _ _) _)) (by positivity)

end BeyondBox.GranvilleCount
