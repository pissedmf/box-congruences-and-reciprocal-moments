module

public import BeyondBox.BilliardLaw.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Int.Interval

/-!
# Uniform distribution in determinant rectangles
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

/-- An integral affine chart on a rectangle. Constants allow the rectangle to
be translated to the origin. -/
structure Chart where
  u : ℤ
  v : ℤ
  m : ℤ
  n : ℤ
  c₁ : ℤ
  c₂ : ℤ
  det : u * n - v * m = 1

namespace Chart

variable (F : Chart)

def R (x : ℤ × ℤ) : ℤ := F.u * x.1 + F.m * x.2 + F.c₁

def S (x : ℤ × ℤ) : ℤ := F.v * x.1 + F.n * x.2 + F.c₂

def back (r s : ℤ) : ℤ × ℤ :=
  (F.n * (r - F.c₁) - F.m * (s - F.c₂), F.u * (s - F.c₂) - F.v * (r - F.c₁))

theorem back_eval (x : ℤ × ℤ) : F.back (F.R x) (F.S x) = x := by
  ext <;> simp only [back, R, S] <;>
    first | linear_combination x.1 * F.det | linear_combination x.2 * F.det

theorem eval_back (r s : ℤ) : F.R (F.back r s) = r ∧ F.S (F.back r s) = s := by
  constructor
  · unfold R back
    dsimp
    linear_combination (r - F.c₁) * F.det
  · unfold S back
    dsimp
    linear_combination (s - F.c₂) * F.det

theorem congruent {P : ℤ} {x y : ℤ × ℤ} :
    (F.R x ≡ F.R y [ZMOD P] ∧ F.S x ≡ F.S y [ZMOD P]) ↔
    (x.1 ≡ y.1 [ZMOD P] ∧ x.2 ≡ y.2 [ZMOD P]) := by
  constructor
  · rintro ⟨hr,hs⟩
    have hx := ((hr.sub_right F.c₁).mul_left F.n).sub ((hs.sub_right F.c₂).mul_left F.m)
    have hy := ((hs.sub_right F.c₂).mul_left F.u).sub ((hr.sub_right F.c₁).mul_left F.v)
    rw [← F.back_eval x, ← F.back_eval y]
    exact ⟨hx, hy⟩
  · rintro ⟨hx,hy⟩
    exact ⟨((hx.mul_left F.u).add (hy.mul_left F.m)).add_right F.c₁,
      ((hx.mul_left F.v).add (hy.mul_left F.n)).add_right F.c₂⟩

end Chart

def box (h b : ℤ) := Ico 0 h ×ˢ Ico 0 b

theorem card_box {h b : ℤ} (hh : 0 ≤ h) (hb : 0 ≤ b) :
    ((box h b).card : ℤ) = h * b := by
  simp [box, card_product, Int.card_Ico, hh, hb]

namespace Chart

variable (F : Chart)

def grid (h b D E : ℤ) :=
  (box h b).filter fun x => D ∣ F.R x ∧ E ∣ F.S x

private def code (D E : ℤ) (x : ℤ × ℤ) :=
  ((x.1 / (D * E), x.2 / (D * E)), (F.R x / D % E, F.S x / E % D))

private lemma congr_mod {D E r s : ℤ} (hr : D ∣ r) (hs : D ∣ s)
    (he : r / D % E = s / D % E) : r ≡ s [ZMOD D * E] := by
  have h : r / D ≡ s / D [ZMOD E] := he
  simpa only [Int.mul_ediv_cancel_of_dvd hr, Int.mul_ediv_cancel_of_dvd hs] using
    (Int.ModEq.mul_left' (c := D) h)

private lemma recover {D E r a : ℤ} (hD : 0 < D) (ha : a ∈ Ico 0 E)
    (he : r ≡ D * a [ZMOD D * E]) : D ∣ r ∧ r / D % E = a := by
  have hr := (he.of_dvd (dvd_mul_right _ _)).dvd_iff.mpr (dvd_mul_right _ _)
  refine ⟨hr, ?_⟩
  have h : D * (r / D) ≡ D * a [ZMOD D * E] := by
    rwa [Int.mul_ediv_cancel_of_dvd hr]
  have h' := Int.ModEq.mul_left_cancel' hD.ne' h
  exact h'.eq.trans (Int.emod_eq_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2)

private lemma lift_tile {P H a : ℤ} (hP : 0 < P) (ha : a ∈ Ico 0 H) (r : ℤ) :
    ∃ x ∈ Ico 0 (H * P), x / P = a ∧ x ≡ r [ZMOD P] := by
  obtain ⟨ha₀,ha₁⟩ := mem_Ico.mp ha
  have hr₀ := Int.emod_nonneg r hP.ne'
  have hr₁ := Int.emod_lt_of_pos r hP
  have hlt : r % P + a * P < (a + 1) * P := by linarith
  refine ⟨r % P + a * P, mem_Ico.mpr ⟨by positivity, hlt.trans_le
    (mul_le_mul_of_nonneg_right (by omega) hP.le)⟩, ?_, ?_⟩
  · have hu := (Int.ediv_lt_iff_lt_mul hP).mpr hlt
    have hl := (Int.le_ediv_iff_mul_le hP).mpr (by omega : a * P ≤ r % P + a * P)
    omega
  · exact Int.add_mul_modulus_modEq_iff.mpr (Int.mod_modEq _ _)

theorem grid_tiles {D E H B : ℤ} (hD : 0 < D) (hE : 0 < E) (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ((F.grid (H * (D * E)) (B * (D * E)) D E).card : ℤ) = H * B * (D * E) := by
  have hP := mul_pos hD hE
  have hc : (F.grid (H * (D * E)) (B * (D * E)) D E).card =
      (box H B ×ˢ box E D).card := by
    refine card_bij (fun x _ => F.code D E x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx,_,_⟩ := mem_filter.mp hx
      obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
      refine mem_product.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨Int.ediv_nonneg
        (mem_Ico.mp hx₁).1 hP.le, (Int.ediv_lt_iff_lt_mul hP).mpr (mem_Ico.mp hx₁).2⟩,
        mem_Ico.mpr ⟨Int.ediv_nonneg (mem_Ico.mp hx₂).1 hP.le,
          (Int.ediv_lt_iff_lt_mul hP).mpr (mem_Ico.mp hx₂).2⟩⟩, mem_product.mpr
        ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hE.ne', Int.emod_lt_of_pos _ hE⟩,
        mem_Ico.mpr ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩⟩⟩
    · intro x hx y hy hxy
      obtain ⟨_,hx₁,hx₂⟩ := mem_filter.mp hx
      obtain ⟨_,hy₁,hy₂⟩ := mem_filter.mp hy
      simp only [code, Prod.mk.injEq] at hxy
      have hr := congr_mod hx₁ hy₁ hxy.2.1
      have hs := congr_mod hx₂ hy₂ hxy.2.2
      rw [mul_comm E D] at hs
      obtain ⟨h₁,h₂⟩ := F.congruent.mp ⟨hr,hs⟩
      exact Prod.ext (Int.ext_ediv_modEq hxy.1.1 h₁) (Int.ext_ediv_modEq hxy.1.2 h₂)
    · rintro ⟨⟨i,j⟩,⟨a,b⟩⟩ h
      obtain ⟨hij,hab⟩ := mem_product.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      let q := F.back (D * a) (E * b)
      obtain ⟨x,hx,hi',hx'⟩ := lift_tile hP hi q.1
      obtain ⟨y,hy,hj',hy'⟩ := lift_tile hP hj q.2
      obtain ⟨hr,hs⟩ := (F.congruent (x := (x,y)) (y := q)).mpr ⟨hx',hy'⟩
      unfold q at hr hs
      rw [(F.eval_back _ _).1] at hr
      rw [(F.eval_back _ _).2, mul_comm D E] at hs
      obtain ⟨hd,ha'⟩ := recover hD ha hr
      obtain ⟨he,hb'⟩ := recover hE hb hs
      refine ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hd,he⟩, ?_⟩
      simp only [code, hi', hj', ha', hb']
  rw [hc, card_product, Nat.cast_mul, card_box hH hB, card_box hE.le hD.le, mul_comm E D]

end Chart

namespace Chart

theorem grid_mono (F : Chart) {H B H' B' : ℤ} (hH : H ≤ H') (hB : B ≤ B') (D E : ℤ) :
    F.grid H B D E ⊆ F.grid H' B' D E := by
  refine filter_subset_filter _ ?_
  exact product_subset_product (Ico_subset_Ico_right hH) (Ico_subset_Ico_right hB)

private theorem bracket {H P : ℤ} (hH : 0 ≤ H) (hP : 0 < P) :
    0 ≤ H / P ∧ (H / P) * P ≤ H ∧ H ≤ (H / P + 1) * P := by
  exact ⟨Int.ediv_nonneg hH hP.le, (Int.le_ediv_iff_mul_le hP).mp le_rfl,
    ((Int.ediv_lt_iff_lt_mul hP).mp (by omega : H / P < H / P + 1)).le⟩

theorem grid_error (F : Chart) {H B D E : ℤ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hD : 0 < D) (hE : 0 < E) :
    |((F.grid H B D E).card : ℝ) - H * (B : ℝ) / ((D : ℝ) * E)| ≤
      H + (B : ℝ) + D * (E : ℝ) := by
  let P := D * E
  have hP := mul_pos hD hE
  obtain ⟨hu,hu₁,hu₂⟩ := bracket hH hP
  obtain ⟨hv,hv₁,hv₂⟩ := bracket hB hP
  have hlo := card_le_card (F.grid_mono hu₁ hv₁ D E)
  have hhi := card_le_card (F.grid_mono hu₂ hv₂ D E)
  have h₁ : H / P * (B / P) * P ≤ ((F.grid H B D E).card : ℤ) := by
    rw [← F.grid_tiles hD hE hu hv]
    exact_mod_cast hlo
  have h₂ : ((F.grid H B D E).card : ℤ) ≤ (H / P + 1) * (B / P + 1) * P := by
    rw [← F.grid_tiles hD hE (add_nonneg hu zero_le_one) (add_nonneg hv zero_le_one)]
    exact_mod_cast hhi
  have h₃ := mul_le_mul hu₁ hv₁ (mul_nonneg hv hP.le) hH
  have h₄ := mul_le_mul hu₂ hv₂ hB (hH.trans hu₂)
  have h₅ := mul_le_mul_of_nonneg_right hu₁ hP.le
  have h₆ := mul_le_mul_of_nonneg_right hv₁ hP.le
  have lo : H * B ≤ (((F.grid H B D E).card : ℤ) + (H + B + P)) * P := by
    unfold P at *
    linarith only [h₄, h₅, h₆, mul_le_mul_of_nonneg_right h₁ hP.le]
  have hi : ((F.grid H B D E).card : ℤ) * P ≤ H * B + (H + B + P) * P := by
    unfold P at *
    linarith only [h₃, h₅, h₆, mul_le_mul_of_nonneg_right h₂ hP.le]
  have hp : 0 < (D : ℝ) * E := by positivity
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, add_comm _ (_ / _), ← sub_le_iff_le_add, le_div_iff₀ hp]
    rw [sub_mul, sub_le_iff_le_add]
    exact_mod_cast hi
  · rw [sub_le_iff_le_add', div_le_iff₀ hp]
    exact_mod_cast lo

end Chart

end BeyondBox.BilliardLaw
