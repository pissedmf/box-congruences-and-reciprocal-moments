module

public import BeyondBox.SphereCaps.Denominator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Projective height of an integral vector and common divisors
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.SphereCaps

variable {ι : Type} [Fintype ι] (x : ι → ℤ)

def size : ℕ := univ.sup fun i => (x i).natAbs

/-- The usual logarithmic height after division by the content. -/
def h : ℝ := log (size x : ℝ) - log (content x : ℝ)

theorem entry_size (i : ι) : |(x i : ℝ)| ≤ (size x : ℝ) := by
  have hs : (x i).natAbs ≤ size x := le_sup (f := fun i => (x i).natAbs) (mem_univ i)
  exact_mod_cast (show |x i| ≤ (size x : ℤ) by simpa using Int.ofNat_le.mpr hs)

theorem size_le [Nonempty ι] (B : ℝ) (hb : ∀ i, |(x i : ℝ)| ≤ B) : (size x : ℝ) ≤ B := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (x i).natAbs) univ_nonempty
  have hs : size x ≤ (x i).natAbs := Finset.sup_le hi
  exact (Nat.cast_le.mpr hs).trans (by simpa using hb i)

theorem content_pos (hx : x ≠ 0) : 0 < content x := by
  rw [Nat.pos_iff_ne_zero,content,Ne,Finset.gcd_eq_zero_iff]
  exact fun hz => hx (funext fun i => Int.natAbs_eq_zero.mp (hz i (mem_univ i)))

theorem content_le_size (hx : x ≠ 0) : content x ≤ size x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hi)
    (Finset.gcd_dvd (f := fun i => (x i).natAbs) (mem_univ i))).trans
      (le_sup (f := fun i => (x i).natAbs) (mem_univ i))

theorem size_pos (hx : x ≠ 0) : 0 < size x :=
  (content_pos x hx).trans_le (content_le_size x hx)

theorem h_nonneg (hx : x ≠ 0) : 0 ≤ h x :=
  sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr (content_pos x hx))
    (Nat.cast_le.mpr (content_le_size x hx)))

/-- A tuple of cleared lattice sites. -/
abbrev Tuple (t : ℕ) (R : Type) := Fin t × Fin 3 → R

variable {t : ℕ} (j : Fin t) (b : ℕ) (w : Vec ℤ) (X : Fin t → Vec ℤ)

def clear : Tuple t ℤ := fun p => (b : ℤ) * X p.1 p.2 - w p.2

def diff (v : Tuple t ℤ) : Tuple t ℤ := fun p => v p - v (j,p.2)

include j in
theorem content_coprime (hw : Nat.Coprime b (content w)) :
    Nat.Coprime b (content (clear b w X)) := by
  let g := Nat.gcd b (content (clear b w X))
  have hgb : g ∣ b := Nat.gcd_dvd_left _ _
  have hgw : g ∣ content w := by
    apply dvd_content.mpr
    intro i
    have h₁ : (g : ℤ) ∣ (b : ℤ) * X j i :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hgb) _
    have h₂ : (g : ℤ) ∣ (b : ℤ) * X j i - w i :=
      dvd_content.mp (Nat.gcd_dvd_right b (content (clear b w X))) (j,i)
    simpa using dvd_sub h₁ h₂
  exact Nat.dvd_one.mp (hw.gcd_eq_one ▸ Nat.dvd_gcd hgb hgw)

/-- Both the common denominator and the content divide every cleared
difference, and they are coprime. -/
theorem content_product (hw : Nat.Coprime b (content w)) :
    b * content (clear b w X) ∣ content (diff j (clear b w X)) := by
  apply (content_coprime (j := j) b w X hw).mul_dvd_of_dvd_of_dvd
  · apply dvd_content.mpr
    intro p
    exact ⟨X p.1 p.2 - X j p.2,by simp only [diff,clear]; ring⟩
  exact dvd_content.mpr fun p => dvd_sub (content_dvd _ p) (content_dvd _ (j,p.2))

theorem diff_height {r : ℝ} {z : Vec ℝ} (hb : 0 < b) (hr : 1 ≤ r)
    (hw : Nat.Coprime b (content w)) (hx : ∀ i k, |(X i k : ℝ) - z k| ≤ r)
    (hd : diff j (clear b w X) ≠ 0) :
    h (diff j (clear b w X)) ≤ log (2*r) - log (content (clear b w X) : ℝ) := by
  let _ : Nonempty (Fin t) := ⟨j⟩
  have hs : (size (diff j (clear b w X)) : ℝ) ≤ (b : ℝ) * (2*r) := by
    apply size_le
    rintro ⟨i,k⟩
    have he : |(X i k : ℝ) - X j k| ≤ 2*r := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hx i k)).1,(abs_le.mp (hx i k)).2,
        (abs_le.mp (hx j k)).1,(abs_le.mp (hx j k)).2]
    simp only [diff,clear,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_sub_sub_cancel_right,
      ← mul_sub, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg b)
  have hv : clear b w X ≠ 0 := by intro hz; apply hd; funext i; simp [hz,diff]
  have hp := content_pos _ hv
  have hdv := Nat.le_of_dvd (content_pos _ hd) (content_product j b w X hw)
  have hdv' : (b : ℝ) * content (clear b w X) ≤ content (diff j (clear b w X)) := by
    exact_mod_cast hdv
  have hf := sub_le_sub (log_le_log (Nat.cast_pos.mpr (size_pos _ hd)) hs)
    (log_le_log (by positivity) hdv')
  rw [log_mul (Nat.cast_ne_zero.mpr hb.ne') (show 2*r ≠ 0 by positivity),
    log_mul (Nat.cast_ne_zero.mpr hb.ne') (Nat.cast_ne_zero.mpr hp.ne')] at hf
  unfold h
  linarith

end BeyondBox.SphereCaps
