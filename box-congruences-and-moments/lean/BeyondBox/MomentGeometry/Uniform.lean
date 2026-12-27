module

public import BeyondBox.MomentGeometry.Fibres

/-!
# Choosing one cutoff over all subsets of indices
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MomentGeometry

open scoped Pointwise

variable {t : ℕ} {k : Fin t → ℕ} {admissible : ℕ → ℕ → Prop} {ε C₀ : ℝ}

theorem one_cost {N : ℕ} (hN : 1 ≤ N) (he : 0 < ε) (k : Fin t → ℕ) (p : ℕ) :
    1 ≤ (N : ℝ) ^ ε * cost k N p :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast hN) he.le)
    (cost_one k N p)

theorem scale_cost {D D' : ℝ} (hd : D ≤ D') (k : Fin t → ℕ) (N p : ℕ) (ε : ℝ) :
    D * (N : ℝ) ^ ε * cost k N p ≤ D' * (N : ℝ) ^ ε * cost k N p :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity))
    (zero_le_one.trans (cost_one _ _ _))

theorem empty_restricted (ι : Type) [Fintype ι] [IsEmpty ι] (he : 0 < ε) :
    Restricted ι k admissible ε C₀ := by
  refine ⟨0,1,le_rfl,fun p _ A ha _ _ ν E _ _ => ?_⟩
  have hu : E.card ≤ 1 := card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
  rw [one_mul]
  exact (show (E.card : ℝ) ≤ 1 by exact_mod_cast hu).trans
    (one_cost (card_pos.mpr ha) he k p)

theorem uniform (he : 0 < ε) (h : RegularInput k admissible ε C₀) :
    ∃ (a : ℕ) (D : ℝ), 1 ≤ D ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), A.Nonempty →
        ((A + A).card : ℝ) ≤ C₀ * A.card → admissible A.card p →
        ∀ I : Finset (Fin (∑ j, k j)), Budget I k A a (D * (A.card : ℝ) ^ ε * cost k A.card p) := by
  let ι := Fin (∑ j, k j)
  have all (I : Finset ι) : Restricted I k admissible ε C₀ := by
    rcases eq_empty_or_nonempty I with rfl|hi
    · exact empty_restricted _ he
    exact h I hi
  choose a D hd hc using all
  let C := 1 + ∑ I, D I
  have hd' (I) (_ : I ∈ univ) := zero_le_one.trans (hd I)
  have hC : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg hd')
  refine ⟨univ.sup a,C,hC,fun p _ A hA hAA hu I ν E hv hm => ?_⟩
  have hl : a I ≤ univ.sup a := le_sup (f := a) (mem_univ _)
  have hm' := fun y hy h₁ => hm y hy (Motion.mono h₁ hl)
  have hb : D I ≤ C := (single_le_sum hd' (mem_univ I)).trans (le_add_of_nonneg_left zero_le_one)
  exact (hc I p A hA hAA hu ν E hv hm').trans (scale_cost hb k _ _ _)

end BeyondBox.MomentGeometry
