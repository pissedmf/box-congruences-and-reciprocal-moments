module

public import BeyondBox.MomentGeometry.Samples

/-!
# Proposition 2 on the small range, with arbitrary equations
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}
  {k : Fin t → ℕ} {C₀ ε : ℝ}

namespace Arithmetic

/-- A06 at one simplex, uniform in the coefficients. The geometric
and specialization premises can be derived separately from their models. -/
def SmallCase (ι : Type) [Fintype ι] [DecidableEq ι] (k : Fin t → ℕ) (C₀ : ℝ) :=
  let Λ := Grid.simplex ι (univ.sup k)
  ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ Packing ι k C₀ r C ∧
    ∀ δ : ℝ, 0 < δ → ∃ (a : ℕ) (B : ℝ), 0 ≤ B ∧
      GridEstimate (DigitsOf ι r) (scalarFamily Λ) Λ δ a B (fun _ _ => True)

theorem small_case [Nonempty ι] (he : 0 < ε) (_hk : ∀ j, 0 < k j) (ht : 0 < t)
    (small : SmallCase ι k C₀) : Estimate ι k C₀ ε (Small k) := by
  obtain ⟨r,C,hC,hp,hgrid⟩ := small
  let e := ε / Fintype.card ι
  have he' : 0 < e := div_pos he (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨a,B,hB,hb⟩ := hgrid e he'
  let D := B * overhead (DigitsOf ι r) (fun _ => C) e
  refine ⟨a,max 1 D,le_max_left _ _,fun S hs hreg => ?_⟩
  obtain ⟨P⟩ := hp S
  have h := Sparse.comparison hB he'.le (fun _ => hC) hb P
    (fun i => (S.nonempty i).image _) (fun i => lifts_inj (S.A i))
  have hD : 0 ≤ max 1 D := zero_le_one.trans (le_max_left _ _)
  exact (S.compare ht hs hreg h).trans ((mul_le_mul (le_max_right 1 D)
    (S.charge he) (Real.rpow_nonneg (Nat.cast_nonneg _) _) hD).trans
      (le_mul_of_one_le_right (by positivity) (cost_one _ _ _)))

end Arithmetic

open Arithmetic

def SmallInput (k : Fin t → ℕ) (C₀ : ℝ) :=
  ∀ I : Finset (Fin (∑ j, k j)), I.Nonempty → SmallCase I k C₀

theorem small_regular (he : 0 < ε) (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (small : SmallInput k C₀) :
    RegularInput k (fun N p => ∀ j, N ^ k j ≤ p) ε C₀ := by
  intro I h
  let : Nonempty I := nonempty_coe_sort.mpr h
  exact to_restricted (small_case he hk ht (small I h))

end BeyondBox.MomentGeometry
