module

public import BeyondBox.HyperTranslate.Fourier

/-!
# Uniform averages commute with reduction to a divisor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Targets (char)

variable {q Q : ℕ} [NeZero q] [NeZero Q]

theorem sum_range_zmod {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    (∑ x ∈ range q, f x) = ∑ x, f x := by
  refine sum_nbij' (fun i : ℕ => (i:ZMod q)) ZMod.val (fun _ _ => mem_univ _)
    (fun j _ => mem_range.mpr j.val_lt) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h)
  · exact fun _ _ => ZMod.natCast_zmod_val _

theorem sum_red (h : Q ∣ q) (f : ZMod Q → ℝ) :
    (Q:ℝ) * ∑ x : ZMod q, f (ZMod.castHom h (ZMod Q) x) =
      (q:ℝ) * ∑ x : ZMod Q, f x := by
  let π := ZMod.castHom h (ZMod Q)
  have hh (z : ZMod Q) : (∑ x : ZMod q, f (π x)) = ∑ x : ZMod q, f (π x + z) := by
    obtain ⟨y,rfl⟩ := ZMod.castHom_surjective h z
    symm
    exact Fintype.sum_equiv (Equiv.addRight y) _ _ fun x => congrArg f (map_add π x y).symm
  calc
    _ = ∑ _ : ZMod Q, ∑ x : ZMod q, f (π x) := by simp [π, ZMod.card]
    _ = ∑ z : ZMod Q, ∑ x : ZMod q, f (π x+z) := sum_congr rfl fun z _ => hh z
    _ = ∑ _ : ZMod q, ∑ z, f z := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ =>
        Fintype.sum_equiv (Equiv.addLeft (π x)) _ _ fun _ => rfl
    _ = _ := by simp [ZMod.card]

theorem sum_red_eq (h : Q ∣ q) (f : ZMod Q → ℝ) :
    (∑ x : ZMod q, f (ZMod.castHom h (ZMod Q) x)) =
      ((q:ℝ)/Q) * ∑ x : ZMod Q, f x := by
  rw [div_mul_eq_mul_div, eq_div_iff (NeZero.ne (Q:ℝ)), mul_comm]
  exact sum_red h f

theorem plane_red (h : Q ∣ q) (f : ZMod Q → ZMod Q → ℝ) :
    (∑ x : ZMod q, ∑ y : ZMod q,
      f (ZMod.castHom h (ZMod Q) x) (ZMod.castHom h (ZMod Q) y)) =
      ((q:ℝ)/Q)^2 * ∑ x : ZMod Q, ∑ y, f x y := by
  simp_rw [sum_red_eq h]
  rw [← mul_sum, sum_red_eq h (fun x => ∑ y, f x y), ← mul_assoc, ← sq]

theorem wave_erase (b : ZMod Q → ℂ) (x : ZMod Q) :
    (∑ k ∈ univ.erase 0, b k * char (k*x)) =
      wave (fun k => if k = 0 then 0 else b k) x := by
  rw [wave, ← add_sum_erase _ _ (mem_univ 0)]
  simp only [↓reduceIte, zero_mul, zero_add]
  exact sum_congr rfl fun k hk => by rw [ite_eq_right (mem_erase.mp hk).1]

theorem wave_erase_parseval (b : ZMod Q → ℂ) :
    (∑ x : ZMod Q, ‖∑ k ∈ univ.erase 0, b k * char (k*x)‖^2) =
      (Q:ℝ) * ∑ k ∈ univ.erase 0, ‖b k‖^2 := by
  simp_rw [wave_erase]
  rw [wave_parseval]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ 0)]
  simp only [↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact sum_congr rfl fun k hk => by rw [ite_eq_right (mem_erase.mp hk).1]

end BeyondBox.HyperTranslate
