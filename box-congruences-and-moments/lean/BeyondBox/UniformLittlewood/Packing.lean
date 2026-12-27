module

public import BeyondBox.Primitive.Sectors

/-!
# C10. Separated centres and the number of marked grandchildren
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

variable {ι : Type*} {s : Finset ι} {C : Set ℝ} {z M q δ : ℝ}

/-- A hit at scale `q` has tolerance `δ` plus one tile width.
The estimate also holds for an infinite collection of candidate centres. -/
theorem packed_tiles (f : ι → ℝ) (hM : 0 < M) (hq : 1 ≤ q) (hqM : q ≤ M)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ M)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |f i - f j|)
    (hC : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 1/2 ≤ |c-d|)
    (hh : ∀ i ∈ s, ∃ c ∈ C, |z + q * f i / M - c| ≤ δ + q / M) :
    (s.card : ℝ) ≤ 80 * (q + δ * M) := by
  have hq' : 0 < q := zero_lt_one.trans_le hq
  choose! c hc ht using hh
  have hm : (s.image c).card ≤ (15 : ℝ) * q := by
    refine (Pairs.Primitive.separated (s := s.image c) (fun y => 2*(y-z))
      (show 0 ≤ 6*q by positivity) ?_ ?_).trans (by linarith)
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      obtain ⟨hi₀,hi₁⟩ := hf i hi
      have h₀ : 0 ≤ q * f i / M := by positivity
      have h₁ : q * f i / M ≤ q := (div_le_iff₀ hM).mpr
        (mul_le_mul_of_nonneg_left hi₁ hq'.le)
      have h₂ : q / M ≤ 1 := (div_le_one hM).mpr hqM
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (ht i hi)]
    · intro y hy w hw hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      rw [show 2*(c i-z)-2*(c j-z) = 2*(c i-c j) by ring, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [hC _ (hc i hi) _ (hc j hj) hne]
  have fiber (y : ℝ) : ((s.filter fun i => c i = y).card:ℝ) ≤ 5+2*(M/q*δ) := by
    refine (Pairs.Primitive.separated (s := s.filter fun i => c i = y)
      (fun i => f i - M/q*(y-z)) (show 0 ≤ 1+M/q*δ by positivity) ?_ ?_).trans
      (by linarith)
    · intro i hi
      obtain ⟨hi',rfl⟩ := mem_filter.mp hi
      have he : f i - M/q*(c i-z) = (M/q)*(z+q*f i/M-c i) := by field_simp; ring
      rw [he, abs_mul, abs_of_pos (by positivity : 0 < M/q)]
      refine (mul_le_mul_of_nonneg_left (ht i hi') (by positivity : 0 ≤ M/q)).trans ?_
      rw [mul_add, show M/q*(q/M) = 1 by field_simp]
      exact (add_comm _ _).le
    · intro i hi j hj hne
      rw [sub_sub_sub_cancel_right]
      exact hs _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 hne
  have ht' : ∀ i ∈ s, c i ∈ s.image c := fun _ hi => mem_image_of_mem c hi
  rw [card_eq_sum_card_fiberwise ht', Nat.cast_sum]
  refine (sum_le_sum fun y _ => fiber y).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 5+2*(M/q*δ))).trans ?_
  rw [show 15*q*(5+2*(M/q*δ)) = 75*q+30*(δ*M) by field_simp; ring]
  linarith [mul_nonneg hδ hM.le]


end BeyondBox.UniformLittlewood
