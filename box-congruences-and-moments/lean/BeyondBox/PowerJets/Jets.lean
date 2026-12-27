module

public import BeyondBox.PowerJets.Product
public import BeyondBox.PowerJets.Height

/-!
# Jet polynomials, the induced morphism, and the finite union on field points
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.PowerJets

variable {ι η R : Type} [CommRing R] {m : ℕ}

abbrev Form (ι : Type) := MvPolynomial ι ℚ

/-- Coordinates are indexed from 0 through `m - 1` for jets of length `m`. -/
abbrev JetRing (k ι : Type) [Field k] (m : ℕ) := MvPolynomial (ι × Fin m) k

def series (x : ι × Fin m → R) (i : ι) : R[X] :=
  ∑ n : Fin m, C (x (i,n)) * X^n.val

variable (k : Type) [Field k] [CharZero k]

/-- Polynomial representative of substitution into the universal arc.
Only coefficients of order strictly below `m` are used. -/
def universal (m : ℕ) : Form ι →+* (JetRing k ι m)[X] :=
  MvPolynomial.eval₂Hom (C.comp (MvPolynomial.C.comp (algebraMap ℚ k)))
    (series MvPolynomial.X)

/-- Pullback on coordinate rings of the morphism on jets of length `m`. -/
def morphism (F : η → Form ι) (m : ℕ) : JetRing k η m →+* JetRing k ι m :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun a : η × Fin m =>
    (universal k m (F a.1)).coeff a.2.val

/-- Flatness of every jet morphism, literally module flatness over its target ring. -/
def FlatJets (F : η → Form ι) : Prop :=
  ∀ m, 0 < m → letI := (morphism k F m).toAlgebra
               Module.Flat (JetRing k η m) (JetRing k ι m)

variable {k}

/-- Rational-coefficient polynomials can be evaluated on any characteristic-zero arc. -/
def along (f : ι → k[X]) : Form ι →+* k[X] :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap ℚ k)) f

theorem specialize (x : ι × Fin m → k) (H : Form ι) :
    (universal k m H).map (MvPolynomial.eval x) = along (series x) H := by
  change mapRingHom (MvPolynomial.eval x) (universal k m H) = _
  rw [universal, MvPolynomial.map_eval₂Hom, along]
  refine MvPolynomial.eval₂Hom_congr ?_ ?_ rfl
  · ext q
    simp
  · funext i
    simp [series, map_sum]

variable [Fintype η]

/-- On field-valued jets, the product equation modulo `X^m` is a finite union
of simultaneous coordinate contacts of total length exactly `m`. -/
theorem contact_union (F : η → Form ι) (m : ℕ) :
    {x : ι × Fin m → k | X^m ∣ along (series x) (∏ j, F j)} =
      ⋃ b : Profile η m,
        {x : ι × Fin m → k | ∀ j, X^(b.val j).val ∣ along (series x) (F j)} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, map_prod, divides_prod]

def indices (b : Profile η m) : Finset (η × Fin m) :=
  univ.filter fun a => a.2.val < (b.val a.1).val

theorem mem_indices (b : Profile η m) (a : η × Fin m) :
    a ∈ indices b ↔ a.2.val < (b.val a.1).val := by simp [indices]

theorem card_indices (b : Profile η m) : (indices b).card = m := by
  let e : (Σ j, Fin (b.val j).val) ≃ ↥(indices b) :=
    { toFun := fun ⟨j,n⟩ =>
        ⟨(j,⟨n.val, lt_of_lt_of_le n.isLt (Nat.le_of_lt_succ (b.val j).isLt)⟩),
          (mem_indices b _).mpr n.isLt⟩
      invFun := fun a => ⟨a.val.1, ⟨a.val.2.val, (mem_indices b a.val).mp a.property⟩⟩
      left_inv := fun ⟨_,_⟩ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin, b.property] using
    (Fintype.card_congr e).symm

end BeyondBox.PowerJets
