module

public import BeyondBox.SquareSieve.Local
public import BeyondBox.SquareAlgebra.Lift
public import BeyondBox.SquareTail.Extra

/-!
# Uniform cost of a forbidden residue triple
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron SquareAlgebra SquareTail

variable {p : ℕ} [Fact p.Prime]

def smoothBad (p : ℕ) [Fact p.Prime] : Finset (Residue (p ^ 2)) :=
  (univ : Finset (ZMod (p ^ 2) × ZMod (p ^ 2))).biUnion fun y =>
    (univ.filter fun v => reduce p (y.1 * J y.1 y.2) ≠ 0 ∧ R y.1 y.2 v = 0).image
      (fun v => (y.1, y.2, v))

theorem smoothBad_card (hp : 5 ≤ p) : (smoothBad p).card ≤ 3 * p ^ 4 := by
  have hcard : (univ : Finset (ZMod (p ^ 2) × ZMod (p ^ 2))).card ≤ p ^ 4 := by
    rw [card_univ, Fintype.card_prod, ZMod.card]
    exact le_of_eq (by ring)
  rw [mul_comm]
  unfold smoothBad
  refine cover_size _ _ hcard ?_
  intro y _
  apply card_image_le.trans
  by_cases h : reduce p (y.1 * J y.1 y.2) = 0
  · simp [h]
  · simpa only [h, ne_eq, not_false_eq_true, true_and] using roots_card hp y.1 y.2 h

def forbidden (p : ℕ) [Fact p.Prime] : Finset (Residue (p ^ 2)) :=
  (({0} ×ˢ univ ×ˢ univ) ∪ (lifts (0 : ZMod p) ×ˢ lifts (0 : ZMod p) ×ˢ univ)) ∪
    (singularLifts p ∪ smoothBad p)

theorem forbidden_card (hp : 5 ≤ p) : (forbidden p).card ≤ 20 * p ^ 4 := by
  have hz : (({0} : Finset (ZMod (p ^ 2))) ×ˢ
      (univ : Finset (ZMod (p ^ 2))) ×ˢ (univ : Finset (ZMod (p ^ 2)))).card = p ^ 4 := by
    rw [card_product, card_singleton, card_product, card_univ, ZMod.card]
    ring
  have hg : (lifts (0 : ZMod p) ×ˢ lifts (0 : ZMod p) ×ˢ
      (univ : Finset (ZMod (p ^ 2)))).card ≤ p ^ 4 := by
    rw [card_product, card_product, card_univ, ZMod.card]
    exact (Nat.mul_le_mul (lifts_card _) (Nat.mul_le_mul_right _ (lifts_card _))).trans
      (le_of_eq (by ring))
  unfold forbidden
  refine (card_union_le _ _).trans (le_trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hz.le hg))
      ((card_union_le _ _).trans (Nat.add_le_add (singularLifts_card hp) (smoothBad_card hp)))) ?_)
  omega

theorem mem_forbidden {q : ℕ} (hn : ¬ p ∣ q) {x : Triple} (he : extra p q x) :
    residue (p ^ 2) x ∈ forbidden p := by
  obtain ⟨d,u,v⟩ := x
  have hs (h : (p : ℤ) ∣ R d u v) (h' : (p : ℤ) ∣ d * J d u) :
      residue (p ^ 2) (d,u,v) ∈ singularLifts p := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast_R] at h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, cast_J] at h'
    exact mem_biUnion.mpr ⟨(d,u,v), mem_singular h' h,
      mem_product.mpr ⟨int_lifts d, mem_product.mpr ⟨int_lifts u, int_lifts v⟩⟩⟩
  rcases he with ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact (hn h).elim
  · by_cases hs' : (p : ℤ) ∣ d * J d u
    · exact mem_union_right _ (mem_union_left _
        (hs ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h) hs'))
    · have hR : R (d : ZMod (p ^ 2)) u v = 0 := by
        rw [← cast_R, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
        exact h
      have hJ : reduce p ((d : ZMod (p ^ 2)) * J (d : ZMod (p ^ 2)) u) ≠ 0 := by
        rw [← cast_J, ← Int.cast_mul, map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hs'
      exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨(d,u), mem_univ _,
        mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hJ, hR⟩, rfl⟩⟩))
  · have hz : (d : ZMod (p ^ 2)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
      exact h
    exact mem_union_left _ (mem_union_left _ (mem_product.mpr
      ⟨mem_singleton.mpr hz, mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩))
  · exact mem_union_right _ (mem_union_left _ (hs h h'))
  · have hd : (d : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    have hu : (u : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h'
    exact mem_union_left _ (mem_union_right _ (mem_product.mpr
      ⟨hd ▸ int_lifts d, mem_product.mpr ⟨hu ▸ int_lifts u, mem_univ _⟩⟩))

omit [Fact p.Prime] in
theorem extra_card (s : Finset Triple) (hp : p.Prime) (h : 5 ≤ p)
    {q : ℕ} (hn : ¬ p ∣ q) :
    ((s.filter (extra p q)).image (residue (p ^ 2))).card ≤ 24 * p ^ 4 := by
  let : Fact p.Prime := ⟨hp⟩
  refine le_trans (card_le_card ?_) ((forbidden_card h).trans (Nat.mul_le_mul_right _ (by decide)))
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  exact mem_forbidden hn (mem_filter.mp hx).2

end BeyondBox.SquareSieve
