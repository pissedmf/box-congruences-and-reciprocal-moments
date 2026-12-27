module

public import BeyondBox.TwistDirections.Dyadic

/-!
# The reciprocal-minimum estimate from the radical bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

variable {V Y : Type*} {S : Finset Y} {h w : V → ℝ} {B M : ℝ} {lam : Y → ℝ}

/-- A shortest vector is e times its primitive direction. The inequality
u ≤ e w follows from divisibility by u squared in the root span. -/
structure Minima (S : Finset Y) (h w : V → ℝ) (lam : Y → ℝ) (B M : ℝ) where
  tag : Y → V
  e : Y → ℕ
  u : Y → ℝ
  content : ∀ y ∈ S, 0 < e y
  positive : ∀ y ∈ S, 1 ≤ h (tag y) ∧ 1 ≤ w (tag y)
  lower : ∀ y ∈ S, (e y:ℝ)*h (tag y) ≤ lam y
  upper : ∀ y ∈ S, lam y ≤ B
  minkowski : ∀ y ∈ S, lam y ≤ M * u y
  square : ∀ y ∈ S, u y ≤ (e y:ℝ) * w (tag y)
  mult : ∀ v i, ((S.filter fun y => tag y = v ∧ e y = i).card : ℝ) ≤ M

namespace Minima

variable (D : Minima S h w lam B M)

theorem content_range {y} (hy : y ∈ S) : D.e y ∈ Icc 1 ⌊B⌋₊ := by
  refine mem_Icc.mpr ⟨D.content y hy, Nat.le_floor ?_⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (D.positive y hy).1).trans
    ((D.lower y hy).trans (D.upper y hy))

private theorem one_direction (hB : 1 ≤ B) (hM : 0 ≤ M)
    (v : V) (hv : v ∈ S.image D.tag) :
    (∑ y ∈ S.filter (fun y => D.tag y = v), (lam y)⁻¹) ≤ M * (1+Real.log B) * (h v)⁻¹ := by
  have hh : 0 < h v := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact zero_lt_one.trans_le (D.positive y hy).1
  let t := S.filter fun y => D.tag y = v
  have ht : ∀ y ∈ t, D.e y ∈ Icc 1 ⌊B⌋₊ := fun _ hy => D.content_range (mem_filter.mp hy).1
  have he (i : ℕ) (hi : i ∈ Icc 1 ⌊B⌋₊) :
      (∑ y ∈ t.filter (fun y => D.e y = i), (lam y)⁻¹) ≤ M * (i:ℝ)⁻¹ * (h v)⁻¹ := by
    have hi0 : 0 < i := (mem_Icc.mp hi).1
    have hpoint (y) (hy : y ∈ t.filter (fun y => D.e y = i)) :
        (lam y)⁻¹ ≤ (i:ℝ)⁻¹ * (h v)⁻¹ := by
      obtain ⟨hy,hyi⟩ := mem_filter.mp hy
      obtain ⟨hy,hyv⟩ := mem_filter.mp hy
      have hle := D.lower y hy
      rw [hyi,hyv] at hle
      rw [← mul_inv]
      exact (inv_anti₀ (by positivity) hle)
    have hc : ((t.filter (fun y => D.e y = i)).card:ℝ) ≤ M := by
      simpa [t, filter_filter] using D.mult v i
    refine (sum_le_sum hpoint).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
  rw [← sum_fiberwise_of_maps_to ht (fun y => (lam y)⁻¹)]
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul, ← mul_sum]
  have ha : (∑ i ∈ Icc 1 ⌊B⌋₊, (i:ℝ)⁻¹) ≤ 1 + Real.log B := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_floor_le_one_add_log B hB
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hM) (by positivity)

private theorem direction_sum (hB : 2 ≤ B) (hM : 1 ≤ M) (hb : BoxControl h w (B^2) M) :
    (∑ v ∈ S.image D.tag, (h v)⁻¹) ≤ logs B * (M * (1 + 4*M)) := by
  have hm : 0 < M := by linarith
  have hs (v) (hv : v ∈ S.image D.tag) : h v ∈ Set.Icc 1 B := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have he : 1 ≤ (D.e y:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (D.content y hy)
    exact ⟨(D.positive y hy).1,
      (le_mul_of_one_le_left (zero_le_one.trans (D.positive y hy).1) he).trans
        ((D.lower y hy).trans (D.upper y hy))⟩
  refine dyadic_sum _ _ _ (by linarith) (by positivity) hs ?_
  intro A hA ha t ht hr
  have ha0 : 0 < A := by linarith
  let W := max 1 (A/M)
  have hw : 1 ≤ W := le_max_left _ _
  have hc : (t.card:ℝ) ≤ M * (1 + (2*A)^2/W) := by
    apply hb _ _ (by linarith) (by nlinarith) hw
    intro v hv
    refine ⟨(hr v hv).2.le, ?_⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (ht hv)
    apply max_le (D.positive _ hy).2
    rw [div_le_iff₀ hm]
    have he : 0 < (D.e y : ℝ) := by exact_mod_cast D.content y hy
    have he' := (D.lower y hy).trans ((D.minkowski y hy).trans
      (mul_le_mul_of_nonneg_left (D.square y hy) hm.le))
    apply le_of_mul_le_mul_left _ he
    linarith [mul_le_mul_of_nonneg_left (hr _ hv).1 he.le]
  have hu : (2*A)^2/W ≤ 4*M*A := by
    rw [div_le_iff₀ (by linarith : 0 < W)]
    have hmw : A ≤ W * M := (div_le_iff₀ hm).mp (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hmw ha0.le]
  refine (sum_le_sum (s := t) (fun v hv => inv_anti₀ ha0 (hr v hv).1)).trans ?_
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ ha0]
  linarith [mul_le_mul_of_nonneg_left hu hm.le, mul_le_mul_of_nonneg_left hA hm.le]

include D in
theorem reciprocal (hB : 2 ≤ B) (hM : 1 ≤ M) (hb : BoxControl h w (B^2) M) :
    (∑ y ∈ S, (lam y)⁻¹) ≤
      M * (1+Real.log B) * (logs B * (M * (1+4*M))) := by
  have hm : 0 ≤ M := by linarith
  have hl := Real.log_nonneg (show 1 ≤ B by linarith)
  have ht : ∀ y ∈ S, D.tag y ∈ S.image D.tag := fun _ hy => mem_image_of_mem _ hy
  rw [← sum_fiberwise_of_maps_to ht (fun y => (lam y)⁻¹)]
  refine (sum_le_sum (D.one_direction (by linarith) hm)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (D.direction_sum hB hM hb) (by positivity)

end Minima

end BeyondBox.TwistDirections
