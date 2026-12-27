module

public import BeyondBox.SymmetricCover.Sheets
public import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# The affine coordinate generates precisely the cubic splitting field
-/

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {a : F} {x : K}

def cubicPoly (a : F) : F[X] := X ^ 3 - C a * X - C a

theorem cubic_roots {z : K × K × K} (h : Ordered (algebraMap F K a) z) :
    (cubicPoly a).rootSet K = Set.range (entry z) := by
  have hdeg : (cubicPoly a).degree = 3 := by unfold cubicPoly; compute_degree!
  have hn : cubicPoly a ≠ 0 := by
    intro e
    rw [e, degree_zero] at hdeg
    norm_num at hdeg
  ext y
  rw [mem_rootSet_of_ne hn]
  simp only [cubicPoly, map_sub, map_mul, map_pow, aeval_X, aeval_C, h.split]
  constructor
  · intro he
    simp only [mul_eq_zero, sub_eq_zero] at he
    rcases he with (e | e) | e
    · exact ⟨0, e.symm⟩
    · exact ⟨1, e.symm⟩
    · exact ⟨2, e.symm⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [entry]

theorem cubic_splits {z : K × K × K} (h : Ordered (algebraMap F K a) z) :
    ((cubicPoly a).map (algebraMap F K)).Splits := by
  have he : (cubicPoly a).map (algebraMap F K) =
      (X - C z.1) * (X - C z.2.1) * (X - C z.2.2) := by
    simp only [cubicPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    have h₁ := congrArg (C : K →+* K[X]) h.1
    have h₂ := congrArg (C : K →+* K[X]) h.2.1
    have h₃ := congrArg (C : K →+* K[X]) h.2.2
    simp only [map_zero, map_mul, map_add, map_neg] at h₁ h₂ h₃
    linear_combination X ^ 2 * h₁ - X * h₂ + h₃
  rw [he]
  exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)

theorem generated_field (ha : a ≠ 0) (h : fibre (algebraMap F K a) x) :
    adjoin F {x} = adjoin F ((cubicPoly a).rootSet K) := by
  have ha' : algebraMap F K a ≠ 0 := (map_ne_zero (algebraMap F K)).mpr ha
  rw [cubic_roots (rootTriple_ordered h)]
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    have hq : (rootTriple x).2.1 / (rootTriple x).2.2 = x :=
      congrArg Subtype.val ((chartEquiv _ ha').left_inv ⟨x, h⟩)
    have hs : (rootTriple x).2.1 ∈ adjoin F (Set.range (entry (rootTriple x))) :=
      subset_adjoin _ _ ⟨1, rfl⟩
    have hw : (rootTriple x).2.2 ∈ adjoin F (Set.range (entry (rootTriple x))) :=
      subset_adjoin _ _ ⟨2, rfl⟩
    have he := IntermediateField.div_mem _ hs hw
    rwa [hq] at he
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hx : x ∈ adjoin F {x} := mem_adjoin_simple_self F x
    have hy := add_mem hx (one_mem (adjoin F {x}))
    have hn := add_mem (add_mem (pow_mem hx 2) hx) (one_mem (adjoin F {x}))
    fin_cases i
    · exact IntermediateField.div_mem _ hn hx
    · exact IntermediateField.div_mem _ (neg_mem hn) hy
    · exact IntermediateField.div_mem _ (neg_mem hn) (mul_mem hx hy)

/-- In any extension containing one sheet, that sheet already generates
a splitting field. This includes the nontransitive specializations. -/
theorem coordinate_splitting_field (ha : a ≠ 0) (h : fibre (algebraMap F K a) x) :
    Polynomial.IsSplittingField F (adjoin F {x}) (cubicPoly a) := by
  rw [generated_field ha h]
  exact IntermediateField.adjoin_rootSet_isSplittingField (cubic_splits (rootTriple_ordered h))

end BeyondBox.SymmetricCover
