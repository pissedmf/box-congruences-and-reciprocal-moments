module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Degree of the reduced geometric boundary on the line
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Polynomial

variable {f : ℤ[X]} {n : ℕ}

/-- The affine roots and, when required, the point at infinity. For
integral arguments infinity is included even if the leading coefficient
does not vanish. In the homogeneous case the top coefficient tests the
specialization at infinity. -/
def boundary (f : ℤ[X]) (n j : ℕ) : Finset (Option ℂ) :=
  let roots := (f.map (Int.castRingHom ℂ)).roots.toFinset.image some
  if j = 1 ∨ f.coeff n = 0 then insert none roots else roots

theorem complex_separable (h : Squarefree (f.map (Int.castRingHom ℚ))) :
    (f.map (Int.castRingHom ℂ)).Separable := by
  have hs := (PerfectField.separable_iff_squarefree.mpr h).map (f := algebraMap ℚ ℂ)
  have he : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
    apply RingHom.ext
    intro z
    simp
  rwa [Polynomial.map_map, he] at hs

theorem boundary_card (hs : (f.map (Int.castRingHom ℂ)).Separable) (n j : ℕ) :
    (boundary f n j).card = f.natDegree + if j = 1 ∨ f.coeff n = 0 then 1 else 0 := by
  let p := f.map (Int.castRingHom ℂ)
  let R := p.roots.toFinset.image some
  have hp : p.roots.toFinset.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    exact Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) _
  have hR : R.card = f.natDegree := by
    exact (card_image_of_injective _ (fun _ _ h => Option.some.inj h)).trans hp
  have h₀ : none ∉ R := by simp [R]
  change (if j = 1 ∨ f.coeff n = 0 then insert none R else R).card = _
  split
  · rw [card_insert_of_notMem h₀, hR]
  · rw [hR, add_zero]

theorem integral_degree (hs : (f.map (Int.castRingHom ℂ)).Separable) :
    ((boundary f f.natDegree 1).card : ℤ) - 2 = (f.natDegree : ℤ) - (1 : ℕ) := by
  rw [boundary_card hs, ite_eq_left (Or.inl rfl)]
  omega

/-- Separability at infinity only allows a single added denominator
factor. This is exactly the padding range used in the twist count. -/
theorem binary_degree (hs : (f.map (Int.castRingHom ℂ)).Separable)
    (hn : f.natDegree ≤ n) (hn' : n ≤ f.natDegree + 1) :
    ((boundary f n 2).card : ℤ) - 2 = (n : ℤ) - (2 : ℕ) := by
  rw [boundary_card hs]
  rcases eq_or_lt_of_le hn with h | h
  · have hf : f ≠ 0 := fun h₀ => hs.ne_zero (by rw [h₀, Polynomial.map_zero])
    have h₀ : f.coeff n ≠ 0 := by
      rw [← h]
      exact leadingCoeff_ne_zero.mpr hf
    rw [ite_eq_right (by simp [h₀])]
    omega
  · rw [ite_eq_left (Or.inr (coeff_eq_zero_of_natDegree_lt h))]
    omega

end BeyondBox.RadicalBound
