module

public import BeyondBox.SupportModels.Rows

/-!
# Geometric prerequisites of the measured relative graph
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open BeyondBox.BaseCase

variable {J ι : Type*} [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] {Λ : Finset (J → ℕ)}
  {S : Scale} {V : Fibre S (Σ j, D j)} {L : Layout ι W Λ}
  {B : Base V} {r K N : ℕ} {G : B.Chart r (L.Slots D)}
  {pairs : FixedPair → Prop}

namespace Ready

variable (L) (B) (P : B.Prepared r (L.Slots D))
open MvPolynomial

def parameter (j : Fin r) : P.M.R :=
  P.M.A.poly (Families.insertAt B.D.E.P j (C B.prime))

theorem same (j k : Fin r) : parameter L B P j = parameter L B P k := by
  simp only [parameter,Families.insertAt,eval₂Hom_C]

def original (j : Fin r) : Ideal P.M.R := Ideal.span (Set.range
  (fun a : Option (Fin r × L.Γ) =>
    a.elim (parameter L B P j) (fun q => Rows.equation L P.M q.1 q.2)))

def tests (K : ℕ) (j : Fin r) :=
  Ideal.span (Set.range fun b : ↥(Witness.tests L.Γ K) => Rows.test L P.M j b.val)

def words (K N : ℕ) : Ideal P.M.R :=
  Ideal.span (Set.range fun w : Relative.Paths.Word L.Γ K r N =>
    ∏ i, ∏ j, Rows.test L P.M j (w i j).val)

theorem word_eq (K N : ℕ) :
    words L B P K N = (∏ j, tests L B P K j) ^ N :=
  Relative.Paths.powered_span N
    (fun j (b : ↥(Witness.tests L.Γ K)) => Rows.test L P.M j b.val)

theorem invertible (j : Fin r) : P.unitOn (original L B P j) := by
  apply P.unit_of_entry (a := (j,none))
  have hp : parameter L B P j ∈ original L B P j := Ideal.subset_span ⟨none,rfl⟩
  have hd : parameter L B P j ∣ P.entry (j,none) :=
    map_dvd P.M.A.poly (map_dvd (Families.insertAt B.D.E.P j) B.divides)
  obtain ⟨u,hu⟩ := hd
  rw [hu]
  exact Ideal.mul_mem_right _ _ hp

structure Conditions (K N : ℕ) : Prop extends P.OpenConditions where
  shared : ∀ j k, parameter L B P j = parameter L B P k
  rows : ∀ j a, Rows.equation L P.M j a ≠ 0
  detected : ∀ j, Nonempty L.Γ → ∃ b ∈ Witness.tests L.Γ K, Rows.test L P.M j b ≠ 0
  common : ∀ j, P.unitOn (original L B P j)
  corrected : ∀ j, P.unitOn (original L B P j ⊔ words L B P K N)
  product : words L B P K N = (∏ j, tests L B P K j) ^ N

theorem conditions [Fintype J] (hr : 3 ≤ r) (K N : ℕ) : Conditions L B P K N :=
  ⟨P.open_conditions hr,same L B P,Rows.active L P.M,
    fun j h => Rows.witness L P.M j (Classical.choice h) K,
    invertible L B P,fun j => P.unit_of_le (invertible L B P j) le_sup_left,
    word_eq L B P K N⟩

end Ready

end BeyondBox.SupportModels
