module

public import BeyondBox.Grid.Avoid
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Primitive weighted coordinates and grid interpolation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open MvPolynomial

abbrev Triple := ℤ × ℤ × ℤ

def axis (b : Bool) (x : Triple) : ℚ :=
  if b then (x.2.2 : ℚ) / (x.1 : ℚ) ^ 3 else (x.2.1 : ℚ) / x.1

def axes (x : Triple) : ℚ × ℚ := (axis false x, axis true x)

theorem axes_inj {x y : Triple} (hdx : 0 < x.1) (hdy : 0 < y.1)
    (hpx : IsCoprime x.1 x.2.1) (hpy : IsCoprime y.1 y.2.1) (h : axes x = axes y) :
    x = y := by
  obtain ⟨d, u, v⟩ := x
  obtain ⟨d', u', v'⟩ := y
  simp only [axes, axis, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at *
  have h₀ : (d : ℚ) ≠ 0 := by exact_mod_cast hdx.ne'
  have h₁ : (d' : ℚ) ≠ 0 := by exact_mod_cast hdy.ne'
  have hu : u * d' = u' * d := by exact_mod_cast (div_eq_div_iff h₀ h₁).mp h.1
  have hdd' : d ∣ d' := hpx.dvd_of_dvd_mul_left (by rw [hu]; exact dvd_mul_left _ _)
  have hd'd : d' ∣ d := hpy.dvd_of_dvd_mul_left (by rw [← hu]; exact dvd_mul_left _ _)
  have hd : d = d' := le_antisymm (Int.le_of_dvd hdy hdd') (Int.le_of_dvd hdx hd'd)
  subst d'
  have hv : v = v' := by
    exact_mod_cast (div_left_inj₀ (pow_ne_zero 3 h₀)).mp h.2
  exact ⟨rfl, mul_right_cancel₀ hdx.ne' hu, hv⟩

/-- A relation on all projected tuples bounds the size of the projected set. -/
theorem axis_card {s : ℕ} (S : Finset Triple) (b : Bool) {P : MvPolynomial (Fin s) ℚ}
    (hp : P ≠ 0) (h : ∀ x : Fin s → Triple, (∀ i, x i ∈ S) → eval (axis b ∘ x) P = 0) :
    (S.image (axis b)).card ≤ P.totalDegree := by
  by_contra! hlt
  let T := S.image (axis b)
  have ht : P.totalDegree < Fintype.card T := by simpa [T] using hlt
  obtain ⟨z, hz⟩ := Grid.avoids (u := fun x : T => (x : ℚ)) Subtype.val_injective hp ht
  have hx (i : Fin s) : ∃ x ∈ S, axis b x = z i := mem_image.mp (z i).property
  choose x hxs hxe using hx
  apply hz
  have e : (fun t : T => (t : ℚ)) ∘ z = axis b ∘ x := funext fun i => (hxe i).symm
  rw [e]
  exact h x hxs

theorem triple_card (S : Finset Triple) (hd : ∀ x ∈ S, 0 < x.1)
    (hp : ∀ x ∈ S, IsCoprime x.1 x.2.1) :
    S.card ≤ (S.image (axis false)).card * (S.image (axis true)).card := by
  have hi : Set.InjOn axes S := fun x hx y hy =>
    axes_inj (hd x hx) (hd y hy) (hp x hx) (hp y hy)
  rw [← card_image_of_injOn hi, ← card_product]
  apply card_le_card
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩

end BeyondBox.SquareAlgebra
