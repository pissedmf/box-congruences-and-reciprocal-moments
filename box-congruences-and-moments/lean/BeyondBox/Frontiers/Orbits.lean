module

public import BeyondBox.Frontiers.Fibres
public import BeyondBox.Frontiers.Actions

/-!
# Counting after removing symmetries
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Frontiers

variable {G T Y : Type*} [Group G] [MulAction G T] {π : T → Y}

/-- Invariance is the only compatibility required of the output map. -/
def Preserves (G : Type*) [Group G] [MulAction G T] (π : T → Y) :=
  ∀ (g : G) t, π (g • t) = π t

def induced (h : Preserves G π) : Orbits G T → Y :=
  Quotient.lift π (by
    rintro _ t ⟨g,rfl⟩
    exact h g t)

variable [Fintype T]

def imageSize (π : T → Y) := (univ.image π).card

/-- `C` counts pairs of distinct quotient points, not pairs of parameters. -/
def C (h : Preserves G π) := (collisions univ (induced h)).card

theorem quotient_image (h : Preserves G π) :
    univ.image (induced h) = univ.image π := by
  ext y
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨t,rfl⟩ := Quotient.exists_rep q
    exact ⟨t,hq⟩
  rintro ⟨t,ht⟩
  exact ⟨Quotient.mk _ t,ht⟩

theorem image_le (h : Preserves G π) : imageSize π ≤ J G T := by
  rw [imageSize,← quotient_image h,J]
  exact card_image_le.trans_eq card_univ

/-- Finite first-moment loss on passing from orbits to outputs. -/
theorem orbit_loss (h : Preserves G π) :
    0 ≤ (J G T : ℝ) - imageSize π ∧
    (J G T : ℝ) - imageSize π ≤ (C h : ℝ)/2 := by
  have h₁ : 2*J G T ≤ 2*imageSize π + C h := by
    simpa only [card_univ,quotient_image h,J,imageSize,C] using double_excess univ (induced h)
  have h₂ : 2*(J G T:ℝ) ≤ 2*imageSize π + (C h:ℝ) := by exact_mod_cast h₁
  exact ⟨sub_nonneg.mpr (Nat.cast_le.mpr (image_le h)),by linarith⟩

/-- Retain any collection of orbits and only charge collisions within it. -/
theorem retained_second (h : Preserves G π) (S : Finset (Orbits G T)) :
    S.card^2 ≤ imageSize π * (S.card + (collisions S (induced h)).card) := by
  refine (second_bound S (induced h)).trans (Nat.mul_le_mul_right _ ?_)
  rw [imageSize,← quotient_image h]
  exact card_le_card (image_subset_image (subset_univ _))

theorem retained_lower (h : Preserves G π) (S : Finset (Orbits G T)) (hp : S.Nonempty) :
    (S.card:ℝ)^2 / (S.card + ((collisions S (induced h)).card:ℝ)) ≤ imageSize π := by
  have hs := card_pos.mpr hp
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast retained_second h S

theorem orbit_lower [Nonempty T] (h : Preserves G π) :
    (J G T:ℝ)^2 / ((J G T:ℝ) + C h) ≤ imageSize π := by
  have hu : (univ : Finset (Orbits G T)).Nonempty := card_pos.mp (by
    rw [card_univ]; exact J_pos G T)
  simpa only [card_univ,J,C] using retained_lower h univ hu

variable [Fintype G]

/-- The two error terms have opposite signs before taking absolute values. -/
theorem sharp_count (h : Preserves G π) :
    |(imageSize π:ℝ) - (Fintype.card T:ℝ) / Fintype.card G| ≤
      max (B G T : ℝ) ((C h:ℝ)/2) := by
  obtain ⟨hl,hu⟩ := free_quotient_bounds G T
  obtain ⟨ha,hb⟩ := orbit_loss h
  rw [abs_le]
  constructor
  · linarith [le_max_right (B G T:ℝ) ((C h:ℝ)/2)]
  linarith [le_max_left (B G T:ℝ) ((C h:ℝ)/2)]

theorem count_after_symmetries (h : Preserves G π) :
    |(imageSize π:ℝ) - (Fintype.card T:ℝ) / Fintype.card G| ≤
      (B G T : ℝ) + (C h:ℝ)/2 :=
  (sharp_count h).trans (max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity)))

end BeyondBox.Frontiers
