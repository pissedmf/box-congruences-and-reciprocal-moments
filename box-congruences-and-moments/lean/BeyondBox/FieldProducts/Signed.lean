module

public import BeyondBox.FieldProducts.Quadratic
public import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Algebra.QuadraticAlgebra.Rat
public import Mathlib.Data.Rat.Lemmas

/-!
# The signed quadratic number fields and their discriminants
-/

@[expose] public section

noncomputable section

open NumberField NumberField.InfinitePlace
open scoped Classical

namespace BeyondBox.FieldProducts


/-- A standard quadratic algebra. Nonsquare radicands give fields. -/
abbrev Quad (d : ℤ) := QuadraticAlgebra ℚ (d : ℚ) 0

/-- Signed radicands. -/
def signed (positive : Bool) (N : ℕ) : ℤ := if positive then N else -(N : ℤ)

@[simp] theorem signed_abs (positive : Bool) (N : ℕ) :
    (signed positive N).natAbs = N := by
  cases positive <;> simp [signed]

theorem signed_sqfree (positive : Bool) {N : ℕ} (hN : Squarefree N) :
    Squarefree (signed positive N) :=
  Int.squarefree_natAbs.mp (by simpa only [signed_abs] using hN)

theorem signed_not_square (positive : Bool) {N : ℕ} (hn : 2 ≤ N) (hs : Squarefree N) :
    ¬ IsSquare ((signed positive N : ℤ) : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨x, hx⟩
  have hu := Int.isUnit_iff_natAbs_eq.mp (signed_sqfree positive hs x (dvd_of_eq hx.symm))
  have he := congrArg Int.natAbs hx
  rw [signed_abs, Int.natAbs_mul, hu, one_mul] at he
  omega

/-- The standard discriminant formula for squarefree radicands. -/
def quadD (d : ℤ) : ℤ := if d % 4 = 1 then d else 4 * d

theorem quad_discr {d : ℤ} [Fact (¬ IsSquare (d : ℚ))] (hd : Squarefree d) :
    discr (Quad d) = quadD d := by
  let D := discr (Quad d)
  change D = _
  have hf : Int.IsFundamentalDiscr D := QuadraticField.isFundamentalDiscr_discr (Quad d)
  obtain ⟨e⟩ : Nonempty (Quad d ≃ₐ[ℚ] Quad D) :=
    QuadraticField.nonempty_algEquiv_quadraticAlgebra_discr (Quad d)
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hf with ⟨h, hs⟩ | ⟨h, hs, hu⟩
  · have he := (QuadraticAlgebra.Rat.nonempty_algEquiv_iff hd hs).mp ⟨e⟩
    unfold quadD
    split <;> omega
  · have hm : (D : ℚ) = 4 * ((D / 4 : ℤ) : ℚ) := by
      exact_mod_cast (show D = 4 * (D / 4) by omega)
    let v : Quad D ≃ₐ[ℚ] Quad (D / 4) :=
      QuadraticAlgebra.changeGeneratorEquiv _ 0 (Units.mk0 (2 : ℚ) (by norm_num)) 0
        (by rw [Units.val_mk0, hm]; ring) (by ring)
    have he := (QuadraticAlgebra.Rat.nonempty_algEquiv_iff hd hs).mp ⟨e.trans v⟩
    unfold quadD
    split <;> omega

theorem quad_signature (K : Type*) [Field K] [CharZero K]
    [Algebra.IsQuadraticExtension ℚ K] :
    (0 < discr K → IsTotallyReal K) ∧ (discr K < 0 → IsTotallyComplex K) := by
  have hr := card_add_two_mul_card_eq_rank K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two ℚ K] at hr
  have h := sign_discr K
  constructor
  · intro hp
    apply nrComplexPlaces_eq_zero_iff.mp
    by_contra hne
    rw [Int.sign_eq_one_of_pos hp, show nrComplexPlaces K = 1 by omega] at h
    norm_num at h
  · intro hp
    apply nrRealPlaces_eq_zero_iff.mp
    by_contra hne
    rw [Int.sign_eq_neg_one_of_neg hp, show nrComplexPlaces K = 0 by omega] at h
    norm_num at h

/-- Quadratic fields labelled by their actual signed field discriminants. -/
def signedFields (positive : Bool) : Quadratics ℤ where
  field N := quadD (signed positive N)
  sign D := if positive then 0 < D else D < 0
  disc D := D.natAbs
  injective m n hm hn hs ht he := by
    let : Fact (¬ IsSquare ((signed positive m : ℤ) : ℚ)) :=
      ⟨signed_not_square positive hm hs⟩
    let : Fact (¬ IsSquare ((signed positive n : ℤ) : ℚ)) :=
      ⟨signed_not_square positive hn ht⟩
    have h₁ := signed_sqfree positive hs
    have h₂ := signed_sqfree positive ht
    have he' : discr (Quad (signed positive m)) = discr (Quad (signed positive n)) :=
      (quad_discr h₁).trans (he.trans (quad_discr h₂).symm)
    have heq := (QuadraticAlgebra.Rat.nonempty_algEquiv_iff h₁ h₂).mp
      ((QuadraticField.nonempty_algEquiv_iff_discr_eq _ _).mpr he')
    simpa only [signed_abs] using congrArg Int.natAbs heq
  bound N hN _ := by
    constructor
    · cases positive <;> simp only [quadD, signed, Bool.false_eq_true, ite_false, ite_true] <;>
        split <;> omega
    · have h : (quadD (signed positive N)).natAbs ≤ 4 * N := by
        unfold quadD
        split
        · rw [signed_abs]
          omega
        · rw [Int.natAbs_mul, signed_abs]
          exact le_rfl
      exact_mod_cast h

/-- The witnesses include the actual field, discriminant and signature. -/
theorem signed_field (positive : Bool) {N : ℕ} (hn : 2 ≤ N) (hs : Squarefree N) :
    let : Fact (¬ IsSquare ((signed positive N : ℤ) : ℚ)) :=
      ⟨signed_not_square positive hn hs⟩
    discr (Quad (signed positive N)) = (signedFields positive).field N ∧
      (if positive then IsTotallyReal (Quad (signed positive N))
      else IsTotallyComplex (Quad (signed positive N))) := by
  let : Fact (¬ IsSquare ((signed positive N : ℤ) : ℚ)) :=
    ⟨signed_not_square positive hn hs⟩
  have he : discr (Quad (signed positive N)) = (signedFields positive).field N :=
    quad_discr (signed_sqfree positive hs)
  refine ⟨he, ?_⟩
  have hp := ((signedFields positive).bound N hn hs).1
  rw [← he] at hp
  cases positive
  · exact (quad_signature _).2 hp
  · exact (quad_signature _).1 hp

end BeyondBox.FieldProducts
