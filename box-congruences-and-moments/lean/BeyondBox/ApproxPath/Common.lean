module

public import BeyondBox.ApproxPath.Tests
public import Mathlib.Algebra.Order.Round

/-!
# A common nearest integer across the unimodular family
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.ApproxPath


/-- One pair of integral coordinates works in every member of the grid. -/
theorem coordinates {q₀ q₁ a₀ a₁ : ℤ} (hd : (a₁*q₀-a₀*q₁)^2 = 1) (w k : ℤ) :
    ∃ X Y : ℤ, w = q₀*X+q₁*Y ∧ k = a₀*X+a₁*Y ∧
      ∀ m n : ℤ, (m*a₀+n*a₁)*w-(m*q₀+n*q₁)*k = (a₁*q₀-a₀*q₁)*(n*X-m*Y) := by
  refine ⟨(a₁*q₀-a₀*q₁)*(a₁*w-q₁*k),(a₁*q₀-a₀*q₁)*(q₀*k-a₀*w),?_,?_,?_⟩
  · linear_combination -w*hd
  · linear_combination -k*hd
  · intro m n
    linear_combination -((m*a₀+n*a₁)*w-(m*q₀+n*q₁)*k)*hd

theorem unique_coordinates {q₀ q₁ a₀ a₁ : ℤ} (hd : (a₁*q₀-a₀*q₁)^2 = 1) (w k : ℤ) :
    ∃! p : ℤ × ℤ, w = q₀*p.1+q₁*p.2 ∧ k = a₀*p.1+a₁*p.2 := by
  obtain ⟨X,Y,hw,hk,_⟩ := coordinates hd w k
  refine ⟨(X,Y),⟨hw,hk⟩,?_⟩
  rintro ⟨x,y⟩ ⟨he,hf⟩
  dsimp only at he hf
  have hu := he.symm.trans hw
  have hv := hf.symm.trans hk
  have hn : a₁*q₀-a₀*q₁ ≠ 0 := by
    intro hz
    rw [hz] at hd
    norm_num at hd
  exact Prod.ext (mul_left_cancel₀ hn (by linear_combination a₁*hu - q₁*hv))
    (mul_left_cancel₀ hn (by linear_combination q₀*hv - a₀*hu))

theorem closeZero_iff_round (α t : ℝ) (w : ℕ) :
    closeZero α t w ↔ |α*w-round (α*w)| ≤ t := by
  constructor
  · rintro ⟨k,hk⟩
    exact (round_le _ k).trans hk
  exact fun h => ⟨_,h⟩

theorem nearest_iff {x y z δ : ℝ} (he : |y-x| ≤ δ) (hz : z + δ < 1/2) :
    (∃ k : ℤ, |y-k| ≤ z) ↔ |y-round x| ≤ z := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨k,hk⟩
  have hr : round x = k := by
    rw [round_eq_iff,Set.mem_Ico]
    rw [abs_le] at he hk
    constructor <;> linarith
  rwa [hr]

/-- C04, final section. For each product w there is a single choice of (X,Y).
The moduli, the numerators and even the radii may vary in the equivalence. -/
theorem common_product {q₀ q₁ a₀ a₁ : ℤ} (hd : (a₁*q₀-a₀*q₁)^2 = 1)
    (α : ℝ) (w : ℤ) :
    ∃ X Y : ℤ, w = q₀*X+q₁*Y ∧ round (α*w) = a₀*X+a₁*Y ∧
      ∀ (m n A Q : ℤ) (z δ : ℝ), A = m*a₀+n*a₁ → Q = m*q₀+n*q₁ → 0 < Q →
        |(A:ℝ)/Q*w-α*w| ≤ δ → z + δ < 1/2 →
          ((∃ k : ℤ, |(A:ℝ)/Q*w-k| ≤ z) ↔ |((n*X-m*Y:ℤ):ℝ)| ≤ z*Q) := by
  obtain ⟨X,Y,hw,hk,hg⟩ := coordinates hd w (round (α*w))
  refine ⟨X,Y,hw,hk,?_⟩
  intro m n A Q z δ hA hQ hp he hz
  have hp' : (0:ℝ) < Q := by exact_mod_cast hp
  have hf := hg m n
  rw [← hA,← hQ] at hf
  have h' : (A:ℝ)*w-Q*round (α*w) =
      ((a₁*q₀-a₀*q₁:ℤ):ℝ)*((n*X-m*Y:ℤ):ℝ) := by exact_mod_cast hf
  have hd' : |((a₁*q₀-a₀*q₁:ℤ):ℝ)| = 1 := by
    rcases sq_eq_one_iff.mp hd with h|h <;> simp [h]
  have hm : |(A:ℝ)/Q*w-round (α*w)| * Q = |((n*X-m*Y:ℤ):ℝ)| := by
    calc
      _ = |(A:ℝ)*w-Q*round (α*w)| := by
        rw [show (A:ℝ)*w-Q*round (α*w) = ((A:ℝ)/Q*w-round (α*w))*Q by
          field_simp,abs_mul,abs_of_pos hp']
      _ = _ := by rw [h',abs_mul,hd',one_mul]
  rw [nearest_iff he hz,← hm,mul_le_mul_iff_left₀ hp']

end BeyondBox.ApproxPath
