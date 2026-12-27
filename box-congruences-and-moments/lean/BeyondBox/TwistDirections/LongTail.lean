module

public import BeyondBox.TwistDirections.Dyadic

/-!
# Radical control of omitted square divisors
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistDirections

variable {V Y : Type*} {S : Finset Y} {h w : V → ℝ} {B M x K : ℝ}

theorem count_via_image (S : Finset Y) (tag : Y → V)
    (hf : ∀ v, ((S.filter fun y => tag y = v).card:ℝ) ≤ M) :
    (S.card:ℝ) ≤ (S.image tag).card * M := by
  have he : S.card = ∑ v ∈ S.image tag, (S.filter fun y => tag y = v).card :=
    card_eq_sum_card_fiberwise fun _ hy => mem_image_of_mem tag hy
  rw [he, Nat.cast_sum]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum
    (s := S.image tag) (fun i _ => hf i)

/-- For discarded events label the primitive vector and the prescribed square
part m. The true square part exceeds mK and the real window bounds the height. -/
structure LongWitness (S : Finset Y) (h w : V → ℝ) (B M x K : ℝ) where
  tag : Y → V
  m : Y → ℝ
  size : ∀ y ∈ S, m y ∈ Set.Icc 1 B
  height : ∀ y ∈ S, h (tag y)^2 ≤ M * x * m y
  square : ∀ y ∈ S, K * m y ≤ w (tag y)
  mult : ∀ v, ((S.filter fun y => tag y = v).card:ℝ) ≤ M

theorem LongWitness.bound (W : LongWitness S h w B M x K)
    (hB : 2 ≤ B) (hM : 1 ≤ M) (hx : 1 ≤ x) (hK : 1 ≤ K) (hl : 2*M*x*B ≤ (B^2)^2)
    (hb : BoxControl h w (B^2) M) :
    (S.card:ℝ) ≤ logs B * (M * (M * (1 + 2*M*x / K))) := by
  have hM0 : 0 < M := by linarith
  have hx0 : 0 < x := by linarith
  have hK0 : 0 < K := by linarith
  have step (D : ℝ) (hD : 1 ≤ D) (hD' : D ≤ B) (T : Finset Y) (ht : T ⊆ S)
      (hr : ∀ y ∈ T, D ≤ W.m y ∧ W.m y < 2*D) :
      ∑ _ ∈ T, (1:ℝ) ≤ M * (M * (1 + 2*M*x/K)) := by
    have hd : 0 < D := by linarith
    let H := Real.sqrt (2*M*x*D)
    have h1 : 1 ≤ H := by
      apply Real.one_le_sqrt.mpr
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hM) hx) hD
    have h2 : H ≤ B^2 := by
      apply (Real.sqrt_le_iff.mpr ⟨sq_nonneg _,?_⟩)
      exact (mul_le_mul_of_nonneg_left hD' (by positivity)).trans hl
    have h3 : 1 ≤ K*D := one_le_mul_of_one_le_of_one_le hK hD
    have him : ((T.image W.tag).card:ℝ) ≤ M * (1 + H^2/(K*D)) := by
      apply hb _ _ h1 h2 h3
      intro v hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      constructor
      · have he : h (W.tag y)^2 ≤ 2*M*x*D := by
          have h0 := mul_le_mul_of_nonneg_left (hr y hy).2.le (mul_nonneg hM0.le hx0.le)
          linarith [W.height y (ht hy)]
        exact Real.le_sqrt_of_sq_le he
      · exact (mul_le_mul_of_nonneg_left (hr y hy).1 hK0.le).trans (W.square y (ht hy))
    have he : H^2/(K*D) = 2*M*x / K := by
      rw [show H^2 = 2*M*x*D from Real.sq_sqrt (by positivity)]
      field_simp
    rw [he] at him
    have hm : ∀ v, ((T.filter fun y => W.tag y = v).card:ℝ) ≤ M :=
      fun v => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ht))).trans (W.mult v)
    rw [sum_const, nsmul_eq_mul, mul_one, mul_comm M (M * _)]
    exact (count_via_image T W.tag hm).trans (mul_le_mul_of_nonneg_right him hM0.le)
  simpa using dyadic_sum S W.m (fun _ => 1) (by linarith : 1 ≤ B)
    (by positivity : 0 ≤ M * (M * (1 + 2*M*x / K))) W.size step

end BeyondBox.TwistDirections
