module

public import BeyondBox.SymmetricCover.Cubic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith

/-!
# The rational base stabilizer
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

/-- The two branch pairs have unequal ramification orders. The second condition
is preservation of the quadratic factor up to scale in homogeneous coordinates. -/
def respectsPairs (a b c d : ℚ) : Prop :=
  a * d - b * c ≠ 0 ∧
  ((a + b = c + d ∧ -a + b = c - d) ∨
   (a + b = -(c + d) ∧ -a + b = -c + d)) ∧
  ∃ l : ℚ, ∀ u v : ℚ, branchD (a * u + b * v) (c * u + d * v) = l * branchD u v

theorem matrix_shape {a b c d : ℚ} (h : respectsPairs a b c d) :
    b = 0 ∧ c = 0 ∧ d ≠ 0 ∧ (a = d ∨ a = -d) := by
  obtain ⟨hdet, hA, l, hD⟩ := h
  have h : (a = d ∧ b = c) ∨ (a = -d ∧ b = -c) := by
    rcases hA with ⟨p, m⟩ | ⟨p, m⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hu := hD 1 0
  have hv := hD 0 1
  norm_num [branchD] at hu hv
  have hc : c ^ 2 = 0 := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rw [ha] at hu <;> rw [hb] at hv <;> nlinarith
  have hc' : c = 0 := by simpa using hc
  have hd : d ≠ 0 := by
    intro e
    simp [e, hc'] at hdet
  refine ⟨?_, hc', hd, h.imp And.left And.left⟩
  rcases h with ⟨-, hb⟩ | ⟨-, hb⟩ <;> simp [hb, hc']

def pairStabilizer : Set (ℚ → ℚ) :=
  {f | ∃ a b c d, respectsPairs a b c d ∧ ∀ t : ℚ, f t = (a * t + b) / (c * t + d)}

theorem pairStabilizer_eq : pairStabilizer = {id, fun t => -t} := by
  ext f
  constructor
  · rintro ⟨a, b, c, d, hp, hf⟩
    obtain ⟨rfl, rfl, hd, rfl | rfl⟩ := matrix_shape hp
    · left
      funext t
      rw [hf]
      simp [hd]
    · right
      change f = _
      funext t
      rw [hf]
      simp [neg_div, hd]
  · rintro (rfl | h)
    · refine ⟨1, 0, 0, 1, ⟨by norm_num, Or.inl (by norm_num), 1, ?_⟩, ?_⟩ <;> simp
    · change f = fun t => -t at h
      subst f
      refine ⟨-1, 0, 0, 1, ⟨by norm_num, Or.inr (by norm_num), 1, ?_⟩, ?_⟩ <;>
        simp [branchD]

theorem pairStabilizer_card : pairStabilizer.ncard = 2 := by
  rw [pairStabilizer_eq, Set.ncard_pair]
  intro h
  have := congrFun h 1
  norm_num at this

/-- An actual stabilizer lies between the two explicit lifts and this upper bound. -/
theorem stabilizer_card (Γ : Set (ℚ → ℚ)) (h : Γ ⊆ pairStabilizer)
    (hi : id ∈ Γ) (hs : (fun t => -t) ∈ Γ) : Γ.ncard = 2 := by
  have he : Γ = pairStabilizer := by
    refine Set.Subset.antisymm h ?_
    rw [pairStabilizer_eq]
    exact Set.insert_subset hi (Set.singleton_subset_iff.mpr hs)
  rw [he, pairStabilizer_card]

end BeyondBox.SymmetricCover
