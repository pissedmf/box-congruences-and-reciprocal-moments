module

public import BeyondBox.GranvilleTwists.Discriminant
public import BeyondBox.GranvilleTwists.Kernel
public import Mathlib.Algebra.QuadraticAlgebra.Rat
public import Mathlib.NumberTheory.NumberField.QuadraticField.Basic

/-!
# Identification of the field discriminant and uniqueness of labels
-/

@[expose] public section

noncomputable section

open NumberField NumberField.QuadraticField
open scoped Classical

namespace BeyondBox.GranvilleTwists

theorem discriminant_of_fundamental {D d : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hd : Squarefree d) {u : ℚ} (he : (D:ℚ) = u^2*d) :
    D.natAbs = discrim d := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨h,hf⟩ | ⟨h,hf,hmod⟩
  · have eq := Rat.sq_mul_squarefree_unique hf hd 1 u one_ne_zero (by simpa using he)
    have hh : D ≡ 1 [ZMOD 4] := by change D % 4 = 1 % 4; simpa using h
    rw [← eq, discrim, ite_eq_left hh]
  · have hm : D = 4*(D/4) := by omega
    have he' : (2:ℚ)^2*((D/4:ℤ):ℚ) = u^2*d := by
      rw [← he]
      norm_num
      exact_mod_cast hm.symm
    have eq := Rat.sq_mul_squarefree_unique hf hd 2 u (by norm_num) he'
    have hh : ¬ (D/4 ≡ 1 [ZMOD 4]) := by
      change D/4 % 4 ≠ 1 % 4
      omega
    rw [← eq, discrim, ite_eq_right hh]
    calc
      D.natAbs = (4*(D/4)).natAbs := congrArg Int.natAbs hm
      _ = _ := by rw [Int.natAbs_mul]; rfl

variable (K : Type*) [Field K] [CharZero K] [Algebra.IsQuadraticExtension ℚ K]

/-- Every quadratic field over the rationals has a unique nontrivial
squarefree label, and `discrim` of this label is exactly the absolute
value of its number-field discriminant. -/
theorem quadratic_label :
    ∃! d : ℤ, Squarefree d ∧ d ≠ 1 ∧
      Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (d:ℚ) 0) ∧ (discr K).natAbs = discrim d := by
  have hD := isFundamentalDiscr_discr K
  obtain ⟨e⟩ := nonempty_algEquiv_quadraticAlgebra_discr K
  have hn : (discr K : ℚ) ≠ 0 := by exact_mod_cast hD.ne_zero
  have hx : QuadraticAlgebra.discr (discr K : ℚ) 0 ≠ 0 := by
    simp [QuadraticAlgebra.discr_def,hn]
  obtain ⟨d,hd,⟨f⟩⟩ := QuadraticAlgebra.Rat.exists_squarefree_algEquiv hx
  let u := (f QuadraticAlgebra.omega).im
  have hf := QuadraticAlgebra.discr_eq_im_sq_mul_discr f.toAlgHom f.injective
  rw [AlgEquiv.toAlgHom_apply,QuadraticAlgebra.discr_def,QuadraticAlgebra.discr_def] at hf
  have he : (discr K:ℚ) = u^2*d := by
    unfold u
    linarith only [hf]
  have hne : d ≠ 1 := by
    intro h
    apply not_isSquare_discr K
    rw [← Rat.isSquare_intCast_iff,he,h]
    simpa using IsSquare.sq u
  refine ⟨d, ⟨hd,hne,⟨e.trans f⟩,discriminant_of_fundamental hD hd he⟩, ?_⟩
  rintro t ⟨ht,-,⟨g⟩,-⟩
  exact (QuadraticAlgebra.Rat.nonempty_algEquiv_iff ht hd).mp ⟨g.symm.trans (e.trans f)⟩

end BeyondBox.GranvilleTwists
