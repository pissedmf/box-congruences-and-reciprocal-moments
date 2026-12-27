module

public import BeyondBox.FieldParameters.Rates

/-!
# Truncated homogeneous regions with cusps
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

/-- The argument of `cap` is the squared sup cutoff on the unit region.
The elementary volume bounds and decay at infinity are geometric data. -/
structure Region (θ : ℝ) where
  V : ℝ
  C : ℝ
  a : ℝ
  cap : ℝ → ℝ
  Vpos : 0 < V
  Vle : V ≤ C
  decay : γ θ ≤ a
  nonneg : ∀ x, 0 < x → 0 ≤ cap x
  bounded : ∀ x, 0 < x → cap x ≤ V
  box : ∀ x, 0 < x → cap x ≤ 4 * x
  cusp : ∀ x, 1 ≤ x → V - cap x ≤ C * (1 / x) ^ a

namespace Region
variable {θ T R : ℝ} (G : Region θ)

theorem Cpos : 0 < G.C := G.Vpos.trans_le G.Vle

/-- The weight R is already the correction Q raised to 2/B. -/
def area (T R : ℝ) : ℝ :=
  T ^ 2 * R * G.cap (T ^ (2 * δ) / R)

theorem area_nonneg (hT : 1 ≤ T) (hr : 0 < R) : 0 ≤ G.area T R :=
  mul_nonneg (by positivity) (G.nonneg _ (by positivity))

theorem area_le (hT : 1 ≤ T) (hr : 0 < R) : G.area T R ≤ T ^ 2 * R * G.V :=
  mul_le_mul_of_nonneg_left (G.bounded _ (by positivity)) (by positivity)

theorem area_box (hT : 1 ≤ T) (hr : 0 < R) : G.area T R ≤ 4 * P T ^ 2 := by
  have hp : 0 < T := zero_lt_one.trans_le hT
  refine (mul_le_mul_of_nonneg_left (G.box (T ^ (2 * δ) / R) (by positivity))
    (by positivity : 0 ≤ T ^ 2 * R)).trans_eq ?_
  rw [P, ← Real.rpow_mul_natCast hp.le, show (1+δ) * ((2:ℕ):ℝ) = 2 + 2*δ by
    push_cast; ring, Real.rpow_add hp, Real.rpow_two]
  field_simp

theorem uniform_cusp (hθ : θ < 1) {x : ℝ} (hx : 0 < x) :
    G.V - G.cap x ≤ G.C * (1 / x) ^ γ θ := by
  rcases le_total 1 x with h | h
  · exact (G.cusp _ h).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hx).mpr h) G.decay)
      G.Cpos.le
  · exact (sub_le_self _ (G.nonneg x hx)).trans <| G.Vle.trans <|
      le_mul_of_one_le_right G.Cpos.le
        (Real.one_le_rpow ((one_le_div hx).mpr h) (gamma_pos hθ).le)

theorem area_error {K : ℕ} (hθ : θ < 1) (hT : 1 ≤ T) (hK : 0 < K)
    (hr : 0 < R) (hb : R ≤ G.C * (K : ℝ) ^ θ) :
    |G.area T R - T ^ 2 * G.V * R| ≤
      (G.C ^ 2 * G.C ^ γ θ) * (error θ T * (K : ℝ) ^ β θ) := by
  have hc := G.Cpos
  have hp : 0 < T := zero_lt_one.trans_le hT
  rw [abs_sub_comm, mul_right_comm (T ^ 2) G.V, abs_of_nonneg (sub_nonneg.mpr
    (G.area_le hT hr)), area, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (G.uniform_cusp hθ (by positivity)) (by positivity)).trans ?_
  rw [one_div, inv_div]
  calc
    _ ≤ T ^ 2 * (G.C * (K : ℝ) ^ θ) *
        (G.C * (G.C * (K : ℝ) ^ θ / T ^ (2 * δ)) ^ γ θ) := by
      have hg := gamma_pos hθ
      gcongr
    _ = (G.C ^ 2 * G.C ^ γ θ) *
        (T ^ 2 * (K : ℝ) ^ θ * ((K : ℝ) ^ θ / T ^ (2 * δ)) ^ γ θ) := by
      rw [mul_div_assoc, Real.mul_rpow hc.le (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cusp_gain hθ hT hK) (by positivity)

end Region

end BeyondBox.FieldParameters

/-! ## A power saving for the signed real area before averaging -/

namespace BeyondBox.FieldParameters

variable {θ T D : ℝ} (G : Region θ)

def comparisonCost (D : ℝ) : ℝ :=
  G.C ^ 2 * G.C ^ γ θ + (D + 1) * G.C * G.V

theorem comparisonCost_nonneg (hd : 0 ≤ D) : 0 ≤ comparisonCost G D := by
  have hc := G.Cpos
  have hv := G.Vpos
  unfold comparisonCost
  positivity

/-- A uniform comparison on local samples. No exceptional set is needed
for the cusp calculation, because its exponent may be decreased. -/
theorem signed_area_error {K : ℕ} (B : ℕ) (hθ : θ < 1) (hT : 1 ≤ T) (hK : 0 < K)
    (hd : 0 ≤ D) (ht : (K.divisors.card : ℝ) ^ 2 ≤ D * (K : ℝ) ^ γ θ)
    {R : ℕ → ℝ} (hr : ∀ k, k ∣ K → 0 < R k ∧ R k ≤ G.C * (K : ℝ) ^ θ) :
    |signed (L T) (test B K (fun k ↦ G.area T (R k))) - T ^ 2 * G.V * R K| ≤
      comparisonCost G D * (error θ T * (K : ℝ) ^ β θ) := by
  have hk := hr K dvd_rfl
  have hc := G.Cpos
  have hv := G.Vpos
  have herr : 0 ≤ error θ T := error_nonneg hT
  unfold comparisonCost
  rw [add_mul]
  rcases le_or_gt K (L T) with h | h
  · rw [signed_exact B hK h]
    exact (G.area_error hθ hT hK hk.1 hk.2).trans (le_add_of_nonneg_right (by positivity))
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  let M := T ^ 2 * G.V * (G.C * (K : ℝ) ^ θ)
  have hm : 0 ≤ M := by unfold M; positivity
  have hs : ∀ k, k ∣ K → |G.area T (R k)| ≤ M := by
    intro k he
    obtain ⟨hp, hb⟩ := hr k he
    rw [abs_of_nonneg (G.area_nonneg hT hp)]
    refine (G.area_le hT hp).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have h1 : |T ^ 2 * G.V * R K| ≤ M := by
    have hkr := hk.1
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hk.2 (by positivity)
  have he : (1:ℝ) ≤ (K : ℝ) ^ γ θ :=
    Real.one_le_rpow (by exact_mod_cast hK) (gamma_pos hθ).le
  refine (add_le_add (signed_bound B (L T) hK hm hs) h1).trans ?_
  calc
    _ = ((K.divisors.card : ℝ) ^ 2 + 1) * M := by ring
    _ ≤ ((D + 1) * (K : ℝ) ^ γ θ) * M := by
      apply mul_le_mul_of_nonneg_right _ hm
      rw [add_mul, one_mul]
      exact add_le_add ht he
    _ = (D + 1) * G.C * G.V * (T ^ 2 * ((K : ℝ) ^ γ θ * (K : ℝ) ^ θ)) := by
      unfold M
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (large_excess_gain hθ hT h) (by positivity)

theorem signed_linear {X : Type*} (L : ℕ) (s : Finset X) (w : X → ℝ)
    (f : X → ℕ → ℕ → ℝ) :
    ∑ x ∈ s, w x * signed L (f x) =
      signed L (fun k d ↦ ∑ x ∈ s, w x * f x k d) := by
  unfold signed
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ ↦ sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

theorem abs_weighted_sum {X : Type*} {s : Finset X} {w f g : X → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) {C : ℝ} {m : X → ℝ}
    (hb : ∀ x ∈ s, |f x - g x| ≤ C * m x) :
    |(∑ x ∈ s, w x * f x) - ∑ x ∈ s, w x * g x| ≤ C * ∑ x ∈ s, w x * m x := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun x hx ↦ ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw _ hx), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hb _ hx) (hw _ hx)

end BeyondBox.FieldParameters
