module

public import BeyondBox.Truncation.Cost

/-!
# Beyond the determinant threshold both reduced multipliers survive the cutoff
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {M T R N d e f w v b i j k Z : ℕ} {u p x δ L : ℝ} {a b' : ℤ}

theorem window_abs (h : x ∈ Set.Ico u (u+p)) : |x| ≤ |u|+p := by
  rw [abs_le]
  constructor <;> linarith [h.1,h.2,le_abs_self u,neg_le_abs u]

theorem same_fraction (hw : w ∈ segmentN M) (hv : v ∈ segmentN M)
    (ha : x*w-a ∈ Set.Ico u (u+p)) (hb : x*v-b' ∈ Set.Ico u (u+p))
    (hz : 2*M*(|u|+p) ≤ (Z:ℝ)) (hg : Z < w.gcd v) : (v:ℤ)*a = (w:ℤ)*b' := by
  let D := (v:ℤ)*a-(w:ℤ)*b'
  have hd : (↑(w.gcd v):ℤ) ∣ D := dvd_sub
    (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right w v)) _)
    (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left w v)) _)
  have hx (i : ℕ) (hi : i ∈ segmentN M) (t : ℝ) (ht : t ∈ Set.Ico u (u+p)) :
      |i*t| ≤ M*(|u|+p) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (by exact_mod_cast (seg.mp hi).2) (window_abs ht)
      (abs_nonneg _) (Nat.cast_nonneg _)
  have he : (D:ℝ) = w*(x*v-b')-v*(x*w-a) := by unfold D; push_cast; ring
  have hl : |(D:ℝ)| ≤ Z := by
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add (hx w hw _ hb) (hx v hv _ ha)).trans ?_)
    linarith
  by_contra hn
  have hh : w.gcd v ≤ D.natAbs := Nat.le_of_dvd
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)) (Int.ofNat_dvd_left.mp hd)
  have hD : D.natAbs ≤ Z := by
    have : |D| ≤ (Z:ℤ) := by exact_mod_cast hl
    exact_mod_cast (show (D.natAbs:ℤ) ≤ Z by rw [Int.natCast_natAbs]; exact this)
  omega

theorem multiplier (hw : 0 < w) (h : (v:ℤ)*a = (w:ℤ)*b')
    (hr : w.gcd a.natAbs ≤ R) : w/(w.gcd v) ≤ R := by
  let d := w.gcd v
  have hd := Nat.gcd_pos_of_pos_left v hw
  have hc := Nat.coprime_div_gcd_div_gcd hd
  have he : (v/d)*a.natAbs = (w/d)*b'.natAbs := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs h
  have hh := hc.dvd_of_dvd_mul_left (show w/d ∣ (v/d)*a.natAbs from ⟨_,he⟩)
  have hi : w/d ∣ w := ⟨d,Nat.div_mul_cancel (Nat.gcd_dvd_left w v) |>.symm⟩
  exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw) (Nat.dvd_gcd hi hh)).trans hr

end Variance

end BeyondBox.Pairs
