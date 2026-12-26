module

public import BeyondBox.Cut.Intersection
public import BeyondBox.Cut.Rank

/-!
# One direction shared by all sufficiently rich flats

Maximize the density divided by D^rank. Intersecting with a rich flat
would decrease rank by at least one if the selected group were not
contained in the flat's direction. The gain in the denominator then
outweighs the possible loss of density.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Cut

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Finite W]
  {m : ℕ} (H : Height W m) (h : Widths ι) (a : (ι → ℤ) →+ W) (t : ℝ)

include H

theorem select_group (D : ℝ) (hD : 1 ≤ D) :
    ∃ G, phi h.grid a t ≤ density h a t G * D^m ∧
      ∀ R, R < G → density h a t R * D ≤ density h a t G := by
  let := Fintype.ofFinite (AddSubgroup W)
  have hD' := zero_lt_one.trans_le hD
  obtain ⟨G,_,hG⟩ := exists_max_image univ (fun T => density h a t T / D^(H.rank T))
    univ_nonempty
  have hmax (T) : density h a t T * D^(H.rank G) ≤ density h a t G * D^(H.rank T) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mp (hG T (mem_univ T))
  refine ⟨G, ?_, fun R hR => ?_⟩
  · obtain ⟨T, ht⟩ := max_density h a t
    rw [← ht]
    exact (le_mul_of_one_le_right (density_nonneg _ _ _ _) (one_le_pow₀ hD)).trans
      ((hmax T).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (H.bound T))
      (density_nonneg _ _ _ _)))
  · apply le_of_mul_le_mul_right _ (pow_pos hD' (H.rank R))
    rw [mul_assoc, ← pow_succ']
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (H.strict hR))
      (density_nonneg _ _ _ _)).trans (hmax R)

theorem common (ht : 0 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    ∃ G, phi h.grid a t ≤ density h a t G * (overhead (Fintype.card ι) * k)^m ∧
      ∀ T, phi h.grid a t < k * density h a t T → G ≤ T := by
  let D := overhead (Fintype.card ι)
  have hD : 1 ≤ D := one_le_overhead _
  have hpos : 0 < D := zero_lt_one.trans_le hD
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk'' := zero_lt_one.trans_le hk'
  obtain ⟨G, hG, hmin⟩ := select_group H h a t (D*k)
    (one_le_mul_of_one_le_of_one_le hD hk')
  have hφ := zero_lt_one.trans_le (one_le_phi h.grid_nonempty a t)
  have hg : 0 < density h a t G :=
    pos_of_mul_pos_left (hφ.trans_le hG) (by positivity)
  refine ⟨G,hG,fun T hT => ?_⟩
  by_contra he
  have hi : G ⊓ T < G := lt_of_le_not_ge inf_le_left (fun e => he (e.trans inf_le_right))
  have h₁ := intersection h a t G T ht
  have h₂ := hmin (G ⊓ T) hi
  have bad : density h a t G * ((k : ℝ) * density h a t T) ≤
      density h a t G * phi h.grid a t := by
    calc
      _ = density h a t G * density h a t T * k := by ring
      _ ≤ D * phi h.grid a t * density h a t (G ⊓ T) * k :=
        mul_le_mul_of_nonneg_right h₁ hk''.le
      _ = density h a t (G ⊓ T) * (D*k) * phi h.grid a t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hφ.le
  exact (mul_lt_mul_of_pos_left hT hg).not_ge bad

end BeyondBox.Cut
