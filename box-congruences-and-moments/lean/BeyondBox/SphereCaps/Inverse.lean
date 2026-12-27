module

public import BeyondBox.SphereCaps.Height
public import BoxMoments.Metrics.Size

/-!
# The inverse chart and the height of fixed polynomial coordinates
-/

@[expose] public section

noncomputable section

open Finset Real MvPolynomial BoxMoments
open scoped Classical

namespace BeyondBox.SphereCaps

variable {ι : Type} [Fintype ι] (x : ι → ℤ)

def primitive (i : ι) := x i / content x

theorem content_size (hx : x ≠ 0) : content x ∣ size x := by
  obtain ⟨j,_⟩ := Function.ne_iff.mp hx
  obtain ⟨i,hi,hm⟩ := exists_max_image univ (fun k => (x k).natAbs)
    (show (univ : Finset ι).Nonempty from ⟨j,mem_univ _⟩)
  have he : size x = (x i).natAbs := le_antisymm (Finset.sup_le hm)
    (le_sup (f := fun k => (x k).natAbs) hi)
  rw [he]
  exact Finset.gcd_dvd hi

theorem h_projective (hx : x ≠ 0) : h x = Metrics.projective x := by
  have hg := content_pos x hx
  have hl : 1 ≤ size x / content x := (Nat.le_div_iff_mul_le hg).mpr
    (by simpa using content_le_size x hx)
  change h x = log (max 1 ((size x / content x : ℕ) : ℝ))
  rw [max_eq_right (Nat.one_le_cast.mpr hl),Nat.cast_div (content_size x hx),
    log_div (Nat.cast_ne_zero.mpr (size_pos x hx).ne') (Nat.cast_ne_zero.mpr hg.ne')]
  · rfl
  · exact Nat.cast_ne_zero.mpr hg.ne'

theorem primitive_total (hx : x ≠ 0) :
    Metrics.total (primitive x) ≤ Fintype.card ι * h x := by
  have hg := content_pos x hx
  have ht (i : ι) : (primitive x i).natAbs ≤ size x / content x := by
    apply (Nat.le_div_iff_mul_le hg).mpr
    have he := congrArg Int.natAbs (Int.ediv_mul_cancel (content_dvd x i))
    rw [Int.natAbs_mul, Int.natAbs_natCast] at he
    exact he.trans_le (le_sup (f := fun k => (x k).natAbs) (mem_univ i))
  rw [h_projective x hx]
  unfold Metrics.total
  calc
    _ ≤ ∑ _ : ι, Metrics.projective x := by
      refine sum_le_sum fun i _ => log_le_log (Metrics.level_pos _) ?_
      exact max_le_max le_rfl (Nat.cast_le.mpr (ht i))
    _ = _ := by simp

/-- The polynomial coordinates may have arbitrary fixed degrees. The
chart input need only identify the height up to a bounded term. -/
theorem inverse_control {m : ℕ} (P : Fin (m+1) → MvPolynomial ι ℤ) (C : ℝ) :
    ∃ N : ℕ, ∀ x : ι → ℤ, x ≠ 0 →
      Metrics.projective (fun i => eval (primitive x) (P i)) + C ≤
        ((N : ℝ)+1) * (h x + 1) := by
  obtain ⟨A,hA,hP⟩ := Metrics.bound P
  obtain ⟨N,hN⟩ := exists_nat_gt (A*(1+Fintype.card ι) + |C|)
  refine ⟨N,fun x hx => ?_⟩
  have hz := h_nonneg x hx
  have hf := primitive_total x hx
  have ha : 0 ≤ A := by positivity
  have hsum : 1 + Metrics.total (primitive x) ≤
      (1 + Fintype.card ι) * (h x + 1) := by
    linarith [show 0 ≤ (Fintype.card ι : ℝ) by positivity]
  have hh := mul_le_mul_of_nonneg_left hsum ha
  have hh' := mul_le_mul_of_nonneg_right hN.le (show 0 ≤ h x + 1 by positivity)
  linarith only [hP (primitive x), hh,hh',le_abs_self C,mul_nonneg (abs_nonneg C) hz,hz]

end BeyondBox.SphereCaps
