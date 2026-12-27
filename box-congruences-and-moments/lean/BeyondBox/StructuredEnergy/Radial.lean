module

public import BeyondBox.StructuredEnergy.Lift
public import BeyondBox.StructuredEnergy.Majorant
public import Mathlib.Algebra.Field.GeomSum

/-!
# Radial majorization and cancellation by the four Gaussian units
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {p H : ℕ} [Fact p.Prime] {τ : ZMod p} {V : ℤ → ℝ}

structure Cutoff (H : ℕ) (V : ℤ → ℝ) : Prop where
  nonneg : ∀ m, 0 ≤ V m
  bounded : ∀ m, V m ≤ 1
  inner : ∀ m, m ≤ 2 * (H:ℤ) ^ 2 → 1 ≤ V m

def radial (τ : ZMod p) (H : ℕ) (V : ℤ → ℝ) (u : ZMod p) : ℝ :=
  ∑ z ∈ quarter H ×ˢ range 4 with liftValue τ z = u, V (sizeSq z.1)

def idealSum (τ : ZMod p) (H : ℕ) (V : ℤ → ℝ) (χ : DirichletCharacter ℂ p) : ℂ :=
  transform (quarter H) (reduce τ) (fun z => V (sizeSq z)) χ

theorem radial_majorizes (hτ : τ ^ 2 = -1) (hV : Cutoff H V)
    {u : ZMod p} (hu : u ∈ diff (progression τ H)) : 1 ≤ radial τ H V u := by
  obtain ⟨z,hz,he,hs⟩ := difference_lift hτ hu
  exact (hV.inner _ hs).trans <| single_le_sum (f := fun z => V (sizeSq z.1))
    (fun _ _ => hV.nonneg _) (mem_filter.mpr ⟨hz,he⟩)

theorem radial_transform (τ : ZMod p) (H : ℕ) (V : ℤ → ℝ)
    (χ : DirichletCharacter ℂ p) :
    transform (univ.erase 0) id (radial τ H V) χ =
      idealSum τ H V χ * ∑ j ∈ range 4, (χ τ) ^ j := by
  let S := quarter H ×ˢ range 4
  let g := fun z : (ℤ × ℤ) × ℕ => (V (sizeSq z.1) : ℂ) * χ (liftValue τ z)
  calc
    _ = ∑ u, (radial τ H V u : ℂ) * χ u := by
      unfold transform
      rw [← add_sum_erase _ _ (mem_univ (0:ZMod p))]
      simp [MulChar.map_zero]
    _ = ∑ u, ∑ z ∈ S with liftValue τ z = u, g z := by
      refine sum_congr rfl fun u _ => ?_
      rw [radial, Complex.ofReal_sum, sum_mul]
      exact sum_congr rfl fun z hz => by simp only [g,(mem_filter.mp hz).2]
    _ = ∑ z ∈ S, g z := sum_fiberwise S (liftValue τ) g
    _ = _ := by
      unfold S idealSum transform
      rw [sum_product, sum_mul_sum]
      refine sum_congr rfl fun z _ => sum_congr rfl fun j _ => ?_
      simp only [g, liftValue, map_mul, map_pow]
      ring

theorem units_sum (hτ : τ ^ 2 = -1) (χ : DirichletCharacter ℂ p) :
    (∑ j ∈ range 4, (χ τ) ^ j) = if χ τ = 1 then 4 else 0 := by
  have h₄ : τ ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hτ, neg_one_sq]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [geom_sum_eq h, ← map_pow, h₄, map_one, sub_self, zero_div]

theorem principal_bound (hτ : τ ^ 2 = -1) (hH : 0 < H) (hV : Cutoff H V) :
    ‖transform (univ.erase 0) id (radial τ H V) 1‖ ≤ 24 * (H:ℝ) ^ 2 := by
  have hi : ‖idealSum τ H V 1‖ ≤ 6 * (H:ℝ)^2 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ quarter H, (1:ℝ) := by
        refine sum_le_sum fun z _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hV.nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hV.bounded _)).trans
          (DirichletCharacter.norm_le_one _ _)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast quarter_card hH
  rw [radial_transform, units_sum hτ, norm_mul]
  split
  · norm_num
    linarith
  · simp

theorem gaussian_compare {B : ℝ} {W : Finset (ZMod p)} (hτ : τ ^ 2 = -1)
    (hH : 0 < H) (hV : Cutoff H V) (hB : 0 ≤ B) (hw : 0 ∉ W)
    (h : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ τ = 1 → ‖idealSum τ H V χ‖ ≤ B) :
    (p.totient : ℝ) * (diff (progression τ H)).mulEnergy W ≤
      (24 * (H:ℝ)^2) ^ 2 * (W.card:ℝ)^2 + (4 * B)^2 * ((p.totient : ℝ) * W.card) := by
  apply energy_majorant (f := radial τ H V) (notMem_erase _ _) _ hw
    (fun _ _ => sum_nonneg fun _ _ => hV.nonneg _) (fun _ => radial_majorizes hτ hV)
    (principal_bound hτ hH hV)
  · intro χ hχ
    rw [radial_transform, units_sum hτ χ, norm_mul]
    split
    · rename_i hχτ
      norm_num
      linarith [h χ hχ hχτ]
    · simp
      positivity
  · exact fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩

end BeyondBox.StructuredEnergy
