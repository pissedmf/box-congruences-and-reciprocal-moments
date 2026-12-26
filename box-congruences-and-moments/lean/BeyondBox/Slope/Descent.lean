module

public import BeyondBox.Slope.Perturb

/-!
# A fixed-field test for all degrees

The degree need not attain any maximum. Neither a finite extension nor
a finite set of symmetries is needed.
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

namespace BeyondBox.Slope

variable {K I : Type*} [Field K] [Fintype I]

variable {G : Set (K ≃+* K)} {d : Space K I → ℝ}

theorem approximate (H : Laws G d) {ε : ℝ} (he : 0 < ε) :
    ∃ U, Defined G U ∧ ∀ V, d V < d U + ((Fintype.card I:ℝ)^2 + 1)*ε := by
  let T := Set.range (potential d ε)
  have hb : BddAbove T := by
    obtain ⟨C,hC⟩ := H.bounded
    refine ⟨C + ε*(Fintype.card I:ℝ)^2,?_⟩
    rintro _ ⟨U,rfl⟩
    exact add_le_add (hC U) (mul_le_mul_of_nonneg_left (square_bound U) he.le)
  have ht : T.Nonempty := ⟨_,⊥,rfl⟩
  obtain ⟨_,⟨U,rfl⟩,hU⟩ := exists_lt_of_lt_csSup ht (sub_lt_self (sSup T) he)
  have hmax (V) : potential d ε V < potential d ε U + ε := by
    have h : potential d ε V ≤ sSup T := le_csSup hb ⟨V,rfl⟩
    linarith
  refine ⟨U,descent fun σ hσ => ?_,fun V => ?_⟩
  · by_contra hn
    have hc := add_lt_add (hmax (U ⊔ conjugate σ U)) (hmax (U ⊓ conjugate σ U))
    linarith only [hc,increase H U hσ hn he]
  have h := hmax V
  have hu := mul_le_mul_of_nonneg_left (square_bound U) he.le
  have hv : 0 ≤ ε * (finrank K V : ℝ)^2 := by positivity
  unfold potential at h
  linarith only [h,hu,hv]

theorem nonpositive (H : Laws G d) (fixed : ∀ U, Defined G U → d U ≤ 0) (V) : d V ≤ 0 := by
  by_contra! hv
  obtain ⟨ε,he,hε⟩ := exists_pos_mul_lt hv ((Fintype.card I:ℝ)^2 + 1)
  obtain ⟨U,hu,h⟩ := approximate H he
  linarith only [h V,hε,fixed U hu]

end BeyondBox.Slope
