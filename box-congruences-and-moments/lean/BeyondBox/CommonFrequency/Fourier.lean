module

public import BeyondBox.CommonFrequency.Orthogonality

/-!
# The translated box and the shared frequency across different targets
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q] {α β : Type*}

/-- A window may be longer than a period. Repeated hits count separately. -/
def hits (x : ZMod q) (L : ℕ) (y : ZMod q) : ℂ :=
  ∑ v ∈ segmentN L, if y + v = x then 1 else 0

theorem hits_fourier (x : ZMod q) (L : ℕ) (y : ZMod q) :
    (q : ℂ) * hits x L y =
      ∑ k : ZMod q, progression k L * char (-k * x) * char (k * y) := by
  simp only [hits, progression, sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have h (k : ZMod q) : char (k * (v : ZMod q)) * char (-k * x) * char (k * y) =
      char ((y + (v : ZMod q) - x) * k) := by
    rw [← addition,← addition]
    congr 1
    ring
  simp only [h,orthogonal,sub_eq_zero]
  split <;> simp

variable (s : Finset α) (t : Finset β) (b : α → ℂ) (p : α → β → ZMod q) (L : ℕ)

def weighted (y : ZMod q) : ℂ :=
  ∑ i ∈ s, b i * ∑ j ∈ t, hits (p i j) L y

def amplitude (k : ZMod q) : ℂ :=
  ∑ i ∈ s, b i * ∑ j ∈ t, char (-k * p i j)

def center : ℂ := (∑ i ∈ s, b i) * t.card * L / (q : ℂ)

theorem weighted_fourier (y : ZMod q) :
    (q : ℂ) * (weighted s t b p L y - center (q := q) s t b L) =
    ∑ k ∈ univ.erase (0 : ZMod q), progression k L * amplitude s t b p k * char (k * y) := by
  rw [mul_sub,sum_erase_eq_sub (mem_univ _)]
  congr 1
  · unfold weighted amplitude
    simp only [mul_sum,sum_mul]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm,hits_fourier,mul_sum]
    exact sum_congr rfl fun k _ => by ring
  · have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    simp [center,amplitude,← sum_mul]
    field_simp

/-- Parseval in the second translation. The entire target sum stays
inside the square. In particular the two target indices can differ. -/
theorem weighted_parseval :
    (∑ y : ZMod q, ‖weighted s t b p L y - center (q := q) s t b L‖ ^ 2) / q =
    (∑ k ∈ univ.erase (0 : ZMod q), ‖progression k L‖ ^ 2 * ‖amplitude s t b p k‖ ^ 2)
      / (q : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h := diagonal (univ.erase (0 : ZMod q))
    (fun k => progression k L * amplitude s t b p k)
  simp only [← weighted_fourier,norm_mul,Complex.norm_natCast,mul_pow,← mul_sum] at h
  field_simp
  exact mul_left_cancel₀ hq.ne' (by rw [mul_comm _ (q : ℝ),← mul_assoc,← sq]; exact h)

end BeyondBox.CommonFrequency
