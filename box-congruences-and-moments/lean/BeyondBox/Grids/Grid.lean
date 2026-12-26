module

public import BeyondBox.Grids.Residue

/-!
# Rational grids restricted to an interval and to a determinant strip
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Hyperbola (congr complete_row)
namespace Grids

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

def point (q A : ℕ) : ℝ := (A:ℝ)/q

def band (q : ℕ) (x y : ℝ) :=
  (segmentN q).filter (fun A => point q A ∈ Set.Ico x y)

theorem band_upper (q : ℕ) (h : x ≤ y) :
    ((band q x y).card:ℝ) ≤ (y-x)*q+1 := by
  rcases q.eq_zero_or_pos with he|hp
  · simp [he,band,segmentN]
  have hq : 0 < (q:ℝ) := by exact_mod_cast hp
  have hi : (band q x y).card ≤ (integers (x*q) (y*q)).card := by
    refine card_le_card_of_injOn Nat.cast ?_ Int.ofNat_injective.injOn
    intro i hi
    obtain ⟨hl,hr⟩ := (mem_filter.mp hi).2
    rw [mem_coe,mem_integers,Set.mem_Ico,Int.cast_natCast]
    exact ⟨(le_div_iff₀ hq).mp hl,(div_lt_iff₀ hq).mp hr⟩
  rw [sub_mul]
  exact (Nat.cast_le.mpr hi).trans (upper_count (by gcongr))

theorem band_lower (hp : 0 < q) (hx : 0 < x) (hy : y ≤ 1) :
    (y-x)*q-1 ≤ ((band q x y).card:ℝ) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast hp
  rw [sub_mul]
  refine (lower_count _ _).trans (Nat.cast_le.mpr ?_)
  have ht {i} (hi : i ∈ integers (x*q) (y*q)) :
      0 < i ∧ i.toNat ∈ band q x y := by
    obtain ⟨hl,hr⟩ := mem_integers.mp hi
    have hu : 0 < i := by exact_mod_cast (mul_pos hx hq).trans_le hl
    have hv : i < (q:ℤ) := by
      have hs := hr.trans_le (mul_le_of_le_one_left hq.le hy)
      exact_mod_cast hs
    refine ⟨hu,mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩⟩
    rw [point,Set.mem_Ico,← Int.cast_natCast,Int.toNat_of_nonneg hu.le]
    exact ⟨(le_div_iff₀ hq).mpr hl,(div_lt_iff₀ hq).mpr hr⟩
  refine card_le_card_of_injOn Int.toNat (fun i hi => (ht hi).2) ?_
  intro i hi j hj he
  have := (ht hi).1
  have := (ht hj).1
  omega

theorem strip {A : ℕ} (hs : A ∈ segmentN q) (ha : q.Coprime A)
    (hb : ¬q ∣ b) (h : |(b:ℝ)*point q A-a| ≤ Z) :
    A ∈ small q b (q*Z) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp hs).1.trans (mem_Icc.mp hs).2
  refine mem_filter.mpr ⟨hs,(b:ℤ)*A-q*a,?_,?_,by rw [sub_sub_cancel]; exact dvd_mul_right _ _⟩
  · intro he
    have hv : (q:ℤ) ∣ (b:ℤ)*A := ⟨a,sub_eq_zero.mp he⟩
    exact hb (ha.dvd_of_dvd_mul_right (by exact_mod_cast hv))
  · have hv := mul_le_mul_of_nonneg_left h hp.le
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp] at hv
    push_cast
    convert hv using 2
    unfold point
    field_simp

end Grids

end Correlation

end BeyondBox.Pairs
