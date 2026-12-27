module

public import BeyondBox.SquareAssembly.Signed

/-!
# The vertical progression formula by finite Fourier inversion
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAssembly

open CubicFourier Filter Topology

namespace Spectrum

variable {N : ℕ} [NeZero N] {Y : Finset ℤ} {g : ℤ → ℂ} {L M : ℝ}

def amplitude (N : ℕ) [NeZero N] (Y : Finset ℤ) (g : ℤ → ℂ) (L : ℝ) (k : ZMod N) :=
  transform (circle N Y g) (-k) / (L : ℂ)

theorem main_eq (Y : Finset ℤ) (g : ℤ → ℂ) (L : ℝ) :
    amplitude N Y g L 0 = (∑ n ∈ Y, g n) / (L : ℂ) := by
  unfold amplitude transform
  simp only [neg_zero,mul_zero,AddChar.map_zero_eq_one,mul_one,circle]
  rw [sum_comm]
  simp

theorem Index.amplitude_bound (A : Index N) (hl : 0 < L) (h : Control Y g L M)
    (k : ZMod N) :
    ‖amplitude N Y g L k‖ * (1 + (A.len k : ℝ) * L / N) ^ 2 ≤ 4 * M := by
  have he : -k = if !(A.sign k) then (A.len k : ZMod N) else -(A.len k : ZMod N) := by
    have h₀ := A.value k
    cases hs : A.sign k <;> simp [hs] at h₀ ⊢
    · exact neg_eq_iff_eq_neg.mpr h₀
    · exact h₀
  rw [amplitude,norm_div,Complex.norm_real,Real.norm_of_nonneg hl.le,
    div_mul_eq_mul_div,div_le_iff₀ hl]
  exact transform_decay _ hl h.size_circle (h.second_circle hl.le) (-k) _
    (oriented_chord (A.bound k) he)

theorem Index.smooth (A : Index N) (hl : 0 < L) (h : Control Y g L M)
    (s : Bool) (n : ℕ) :
    ‖A.coeff (amplitude N Y g L) s n‖ * (1 + ((n : ℝ) + 1) * L / N) ^ 2 ≤ 4 * M := by
  rcases A.coeff_cases (amplitude N Y g L) s n with h₀ | ⟨k,hk,he⟩
  · have hM := (sum_nonneg fun _ _ => norm_nonneg _).trans h.first
    rw [h₀,norm_zero,zero_mul]
    positivity
  · rw [he]
    simpa only [hk,Nat.cast_add,Nat.cast_one] using A.amplitude_bound hl h k

theorem line {N : ℕ} [NeZero N] (Y : Finset ℤ) (g : ℤ → ℂ)
    {H m Q M : ℝ} (hH : 0 < H) (hm : 0 < m) (hN : (N : ℝ) = Q ^ 2)
    (hw : Control Y g (H ^ 3 / m) M) :
    ∃ P : PoissonLine N H m Q (4*M),
      P.main = (∑ n ∈ Y, g n) / ((H ^ 3 / m : ℝ) : ℂ) ∧
      ∀ z, P.mass z = ((m : ℂ) * (Q : ℂ) ^ 2 / (H : ℂ) ^ 3) *
        ∑ y ∈ Y with ((y : ℤ) : ZMod N) = z, g y := by
  let A := indices N
  let L := H ^ 3 / m
  let v := amplitude N Y g L
  have hL : 0 < L := div_pos (pow_pos hH _) hm
  refine ⟨⟨fun z => (N : ℂ) * circle N Y g z / (L : ℂ), v 0, A.coeff v,
    ?_,?_,?_⟩,main_eq Y g L,?_⟩
  · have hM : 0 ≤ M := (sum_nonneg fun _ _ => norm_nonneg _).trans hw.first
    rw [show v 0 = _ from main_eq (N := N) Y g L,
      norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le,div_le_iff₀ hL]
    exact (norm_sum_le _ _).trans (hw.size.trans (mul_le_mul_of_nonneg_right
      (by linarith : M ≤ 4 * M) hL.le))
  · intro s n
    have h := A.smooth hL hw s n
    rw [hN] at h
    unfold L at h
    rw [← mul_div_assoc,div_div] at h
    exact h
  · intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with K hK
    rw [A.regroup v z hK,← inversion]
    unfold v amplitude
    simp_rw [div_mul_eq_mul_div,← sum_div]
  · intro z
    change (N : ℂ) * circle N Y g z / (L : ℂ) = _
    rw [circle,← sum_filter]
    have hN' : (N : ℂ) = (Q : ℂ) ^ 2 := by exact_mod_cast hN
    unfold L
    rw [hN',Complex.ofReal_div,Complex.ofReal_pow]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring

end Spectrum

end BeyondBox.SquareAssembly
