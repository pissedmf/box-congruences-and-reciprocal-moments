module

public import BeyondBox.Specialization.Transfer

/-!
# Inverting many tests in one localization

The constant coefficient of an integral annihilating polynomial is
a multiple of the test value in the order. We only charge the size
of this coefficient, so bounded-degree estimates suffice.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Specialization

variable {J A : Type*} [CommRing A] {M B N e : ℕ} {f : ℤ[X]}

def BoundedValue (M B : ℕ) (x : A) : Prop :=
  ∃ P : ℤ[X], P.eval₂ (Int.castRingHom A) x = 0 ∧
    0 < (P.coeff 0).natAbs ∧ (P.coeff 0).natAbs ≤ M^B

theorem constant_dvd {x : A} {P : ℤ[X]} (h : P.eval₂ (Int.castRingHom A) x = 0) :
    x ∣ ((P.coeff 0).natAbs : A) := by
  let g := eval₂RingHom (Int.castRingHom A) x
  have hd := _root_.map_dvd g (X_dvd_sub_C (p := P))
  rw [map_sub,show g X = x from eval₂_X _ _,show g P = 0 from h,
    show g (C (P.coeff 0)) = (P.coeff 0 : A) from eval₂_C _ _,zero_sub,dvd_neg] at hd
  have h' := _root_.map_dvd (Int.castRingHom A)
    (Int.dvd_natAbs_self (a := P.coeff 0))
  simp only [Int.coe_castRingHom,Int.cast_natCast] at h'
  exact hd.trans h'

theorem model_unit (f : ℤ[X]) (N : ℕ) : IsUnit (N : Model f N) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Model f N) (N : AdjoinRoot f)
  rwa [map_natCast] at h

theorem extend {L : ℕ} (h : N ∣ L) : Nonempty (Model f N →+* Model f L) := by
  let g := algebraMap (AdjoinRoot f) (Model f L)
  have hh : IsUnit (g (N : AdjoinRoot f)) := by
    rw [map_natCast]
    exact isUnit_of_dvd_one ((Nat.cast_dvd_cast h).trans (model_unit f L).dvd)
  exact ⟨IsLocalization.Away.lift _ hh⟩

theorem invert (s : Finset J) (w : J → Model f N)
    (hN : 0 < N) (hN' : N ≤ M^e) (hm : 1 ≤ M)
    (hs : e + B * s.card ≤ M^3)
    (hw : ∀ i ∈ s, BoundedValue M B (w i)) :
    ∃ L : ℕ, 0 < L ∧ L ≤ M^(M^3) ∧
      ∃ g : Model f N →+* Model f L, ∀ i ∈ s, IsUnit (g (w i)) := by
  choose! P hP hp hp' using hw
  let h (i : J) := ((P i).coeff 0).natAbs
  let L := N * ∏ i ∈ s, h i
  have hl : 0 < L := Nat.mul_pos hN (prod_pos hp)
  have hl' : L ≤ M^(M^3) := by
    refine (Nat.mul_le_mul hN' (prod_le_pow_card s h _ hp')).trans ?_
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hm hs
  obtain ⟨g⟩ := extend (f := f) (show N ∣ L from dvd_mul_right _ _)
  refine ⟨L,hl,hl',g,fun i hi => ?_⟩
  have h₁ := _root_.map_dvd g (constant_dvd (hP i hi))
  rw [map_natCast] at h₁
  have h₂ : h i ∣ L := dvd_mul_of_dvd_right (dvd_prod_of_mem h hi) _
  exact isUnit_of_dvd_one (h₁.trans ((Nat.cast_dvd_cast h₂).trans (model_unit f L).dvd))

end BeyondBox.Specialization
