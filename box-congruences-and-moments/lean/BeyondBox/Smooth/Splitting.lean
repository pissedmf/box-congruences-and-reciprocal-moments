module

public import BeyondBox.Smooth.Obstruction
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# A smooth family of gradient rows splits over the polynomial ring

The ideal of scalar multiples of the identity in the matrix image
contains every determinant of a completion. Its generator has no root.
-/

@[expose] public section

noncomputable section

open Finset Matrix Polynomial
open scoped Classical

namespace BeyondBox.Smooth

variable {σ η F : Type*} [Fintype σ] [Fintype η] [DecidableEq σ] [DecidableEq η]
  [Field F] {M : Matrix σ (σ ⊕ η) F[X]} {U : Matrix (σ ⊕ η) σ F[X]}
  {B : Matrix (σ ⊕ η) η F[X]} {v : (σ ⊕ η) → F[X]} {a : ℕ}

def splitIdeal (M : Matrix σ (σ ⊕ η) F[X]) : Ideal F[X] where
  carrier := {p | ∃ U : Matrix (σ ⊕ η) σ F[X], M * U = p • (1 : Matrix σ σ F[X])}
  zero_mem' := ⟨0,by rw [Matrix.mul_zero,zero_smul]⟩
  add_mem' := by
    rintro p q ⟨P,hP⟩ ⟨Q,hQ⟩
    exact ⟨P+Q, by rw [Matrix.mul_add,hP,hQ,add_smul]⟩
  smul_mem' := by
    rintro p q ⟨Q,hQ⟩
    exact ⟨p • Q,by rw [Matrix.mul_smul,hQ,smul_smul]; rfl⟩

theorem completion (T : Matrix η (σ ⊕ η) F[X]) :
    (fromRows M T).det ∈ splitIdeal M := by
  let A := fromRows M T
  refine ⟨A.adjugate.submatrix id Sum.inl,?_⟩
  ext i j : 1
  have h := congrArg (fun P : Matrix (σ ⊕ η) (σ ⊕ η) F[X] => P (.inl i) (.inl j))
    (mul_adjugate A)
  simpa [Matrix.mul_apply,A,Matrix.one_apply] using h

/-- Full row rank expressed as extendibility to an invertible matrix. -/
def Regular (P : Matrix σ (σ ⊕ η) F) : Prop :=
  ∃ T : Matrix η (σ ⊕ η) F, (fromRows P T).det ≠ 0

theorem split_of_regular [IsAlgClosed F]
    (h : ∀ t, Regular (M.map (eval t))) :
    ∃ U : Matrix (σ ⊕ η) σ F[X], M * U = 1 := by
  have hi : (1 : F[X]) ∈ splitIdeal M := by
    rw [Submodule.IsPrincipal.mem_iff_generator_dvd,isUnit_iff_dvd_one.symm,
      isUnit_iff_degree_eq_zero]
    by_contra hn
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hn
    obtain ⟨T,hT⟩ := h t
    let A := fromRows M (liftRows T)
    have hd : Submodule.IsPrincipal.generator (splitIdeal M) ∣ A.det :=
      (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp (completion _)
    have he : (evalRingHom t).mapMatrix A = fromRows (M.map (eval t)) T := by
      ext i j
      change eval t (A i j) = _
      cases i <;> simp [A,liftRows]
    apply hT
    rw [← he,← RingHom.map_det]
    obtain ⟨q,hq⟩ := hd
    rw [hq,map_mul,show evalRingHom t _ = 0 from ht,zero_mul]
  obtain ⟨U,hU⟩ := hi
  exact ⟨U,by rw [hU,one_smul]⟩

end BeyondBox.Smooth
