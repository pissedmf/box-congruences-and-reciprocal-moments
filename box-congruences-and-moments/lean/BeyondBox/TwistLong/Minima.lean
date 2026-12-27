module

public import BeyondBox.TwistLong.Base
public import Mathlib.Order.Lattice.Nat

/-!
# First minima in the projective-root lattices
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLong

open BeyondBox.TwistFrames

variable {A B : ℤ} {u : ℕ} {r : Root} {v : Vec}

def lengths (u : ℕ) (r : Root) : Set ℕ :=
  {n | ∃ v : Vec, Span u r v ∧ v ≠ 0 ∧ size v = n}

/-- The first minimum in the sup norm. -/
def lam (u : ℕ) (r : Root) : ℝ := (sInf (lengths u r) : ℕ)

private theorem near (hr : IsRoot A B u r) :
    ∃ v : Vec, Span u r v ∧ v ≠ 0 ∧ H v ≤ u := by
  let d := r.1
  let g := u / d
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hr.2.1 hr.1
  have hprod : d * g = u := Nat.mul_div_cancel' hr.2.1
  have hg : 0 < g := Nat.pos_of_mul_pos_left (hprod.symm ▸ hr.1 : 0 < d * g)
  let X := Icc (0 : ℤ) u
  let Y := Ico (0 : ℤ) (d ^ 2 : ℕ) ×ˢ Ico (0 : ℤ) (g ^ 2 : ℕ)
  let c := fun v : Vec => (v.2 % ((d ^ 2 : ℕ) : ℤ),
    (v.1 - (r.2 : ℤ) * v.2) % ((g ^ 2 : ℕ) : ℤ))
  have hX : X.card = u + 1 := by
    unfold X
    rw [Int.card_Icc, sub_zero, ← Int.natCast_succ, Int.toNat_natCast]
  have hY : Y.card = u ^ 2 := by
    simp only [Y, card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]
    rw [← mul_pow, hprod]
  have hsize : Y.card < (X ×ˢ X).card := by rw [hY, card_product, hX]; nlinarith
  have hmap : Set.MapsTo c (X ×ˢ X : Finset Vec) Y := by
    intro z _
    have hz (x : ℤ) (n : ℕ) (hn : 0 < n) : x % (n : ℤ) ∈ Ico (0 : ℤ) n := by
      have h : (0 : ℤ) < n := by exact_mod_cast hn
      exact mem_Ico.mpr ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩
    exact mem_product.mpr ⟨hz _ _ (pow_pos hd 2), hz _ _ (pow_pos hg 2)⟩
  obtain ⟨x, hx, y, hy, hn, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hsize hmap
  refine ⟨x - y, ?_, sub_ne_zero.mpr hn, ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    have h₁' := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h₁)
    have h₂' := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h₂)
    change (d : ℤ) ^ 2 ∣ x.2 - y.2 ∧
      (g : ℤ) ^ 2 ∣ x.1 - y.1 - (r.2 : ℤ) * (x.2 - y.2)
    rw [← Int.natCast_pow, ← Int.natCast_pow]
    refine ⟨h₁', ?_⟩
    convert h₂' using 1
    ring
  · have hbound {a b : ℤ} (ha : a ∈ X) (hb : b ∈ X) : |((a - b : ℤ) : ℝ)| ≤ u := by
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp ha
      obtain ⟨h₃, h₄⟩ := mem_Icc.mp hb
      exact_mod_cast (show |a - b| ≤ (u : ℤ) by rw [abs_le]; omega)
    exact max_le (hbound (mem_product.mp hx).1 (mem_product.mp hy).1)
      (hbound (mem_product.mp hx).2 (mem_product.mp hy).2)

theorem lam_exists (hr : IsRoot A B u r) :
    ∃ v : Vec, Span u r v ∧ v ≠ 0 ∧ H v = lam u r := by
  obtain ⟨w, h₁, h₂, _⟩ := near hr
  have hn : (lengths u r).Nonempty := ⟨size w, w, h₁, h₂, rfl⟩
  obtain ⟨z, hz, hz', he⟩ := Nat.sInf_mem hn
  exact ⟨z, hz, hz', by rw [← size_cast, he, lam]⟩

theorem one_le (_hu : 0 < u) (hr : IsRoot A B u r) : 1 ≤ lam u r := by
  obtain ⟨v, _, hn, he⟩ := lam_exists hr
  exact (height_one hn).trans_eq he

theorem lam_lower (_hr : IsRoot A B u r) (hv : Span u r v) (hn : v ≠ 0) : lam u r ≤ H v := by
  rw [lam, ← size_cast]
  exact Nat.cast_le.mpr (Nat.sInf_le (show size v ∈ lengths u r from ⟨v, hv, hn, rfl⟩))

theorem lam_upper (hr : IsRoot A B u r) : lam u r ≤ u := by
  obtain ⟨v, hv, hn, he⟩ := near hr
  exact (lam_lower hr hv hn).trans he

end BeyondBox.TwistLong
