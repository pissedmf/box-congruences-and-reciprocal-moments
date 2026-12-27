module

public import BeyondBox.Icosahedron.Recognition
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Squarefree

/-!
# Regular and quintic discriminants from the local inertia data
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open NumberField Equiv

/-- A labelled degree-five field with a faithful Galois action on its
embeddings into the splitting field. -/
structure RootTower where
  E : Type
  L : Type
  [fieldE : Field E]
  [fieldL : Field L]
  [nfE : NumberField E]
  [nfL : NumberField L]
  [galois : IsGalois ℚ E]
  degree : Module.finrank ℚ L = 5
  labels : Fin 5 ≃ (L →ₐ[ℚ] E)
  ρ : (E ≃ₐ[ℚ] E) →* Perm (Fin 5)
  faithful : Function.Injective ρ
  compatible : ∀ σ i, labels (ρ σ i) = σ.toAlgHom.comp (labels i)

attribute [instance] RootTower.fieldE RootTower.fieldL RootTower.nfE RootTower.nfL
  RootTower.galois

namespace RootTower

variable (T : RootTower)

def Quiet (p : ℕ) : Prop :=
  ∀ P : Ideal (𝓞 T.E), P.IsPrime → (p : 𝓞 T.E) ∈ P →
    P.inertia (T.E ≃ₐ[ℚ] T.E) = ⊥

def Switch (p : ℕ) : Prop :=
  ∀ P : Ideal (𝓞 T.E), P.IsPrime → (p : 𝓞 T.E) ∈ P →
    ∃ σ : T.E ≃ₐ[ℚ] T.E, (T.ρ σ).cycleType = {2,2} ∧
      ∀ τ, τ ∈ P.inertia (T.E ≃ₐ[ℚ] T.E) ↔ τ = 1 ∨ τ = σ

def regularDisc : ℕ := (NumberField.discr T.E).natAbs

def quinticDisc : ℕ := (NumberField.discr T.L).natAbs

/-- A totally real A₅ field with the indicated ramification, and a
totally real quintic subfield given by any of its labelled embeddings. -/
def Realizes (n : ℕ) : Prop :=
  T.ρ.range = alternatingGroup (Fin 5) ∧ IsTotallyReal T.E ∧ IsTotallyReal T.L ∧
    T.regularDisc = n^30 ∧ T.quinticDisc = n^2 ∧
    ∀ p : ℕ, p.Prime → (p ∣ n → T.Switch p) ∧ (¬ p ∣ n → T.Quiet p)

/-- Unramified discriminants and the tame index formula in the two
actions. In the regular action all orbits have size two. -/
structure Indices : Prop where
  quiet : ∀ p : ℕ, p.Prime → T.Quiet p →
    T.regularDisc.factorization p = 0 ∧ T.quinticDisc.factorization p = 0
  tame : ∀ p : ℕ, p.Prime → 2 < p → T.Switch p →
    T.regularDisc.factorization p = Nat.card T.ρ.range - Nat.card T.ρ.range / 2 ∧
    T.quinticDisc.factorization p = Module.finrank ℚ T.L - (1+2)

theorem compare_discr {n D e : ℕ} (hn : 0 < n) (hd : D ≠ 0)
    (h : ∀ p : ℕ, p.Prime → D.factorization p = e * n.factorization p) :
    D = n^e := by
  apply Nat.eq_of_factorization_eq hd (by positivity)
  intro p
  by_cases hp : p.Prime
  · rw [h p hp,Nat.factorization_pow,smul_apply,smul_eq_mul]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

theorem realize {n : ℕ} (hns : Squarefree n)
    (hreal : IsTotallyReal T.E ∧ IsTotallyReal T.L)
    (halt : T.ρ.range ≤ alternatingGroup (Fin 5))
    (h3 : ∃ x ∈ T.ρ.range, orderOf x = 3)
    (h5 : ∃ x ∈ T.ρ.range, orderOf x = 5)
    (hquiet : ∀ p : ℕ, p.Prime → ¬p ∣ n → T.Quiet p)
    (hswitch : ∀ p : ℕ, p.Prime → p ∣ n → 2 < p ∧ T.Switch p)
    (hind : T.Indices) : T.Realizes n := by
  have hg := le_antisymm halt (Icosahedron.alternatingGroup_le_of_orders _ h3 h5)
  have hG : Nat.card T.ρ.range = 60 := by
    rw [hg, nat_card_alternatingGroup,Nat.card_fin]
    decide
  have hfac (p : ℕ) (hp : p.Prime) :
      T.regularDisc.factorization p = 30 * n.factorization p ∧
      T.quinticDisc.factorization p = 2 * n.factorization p := by
    by_cases h : p ∣ n
    · obtain ⟨hp',hs⟩ := hswitch p hp h
      have hi := hind.tame p hp hp' hs
      rw [hG,T.degree] at hi
      rw [Nat.factorization_eq_one_of_squarefree hns hp h]
      exact hi
    · simpa only [Nat.factorization_eq_zero_of_not_dvd h,mul_zero] using
        hind.quiet p hp (hquiet p hp h)
  refine ⟨hg,hreal.1,hreal.2,?_,?_,fun p hp => ⟨fun h => (hswitch p hp h).2,hquiet p hp⟩⟩
  · exact compare_discr (Nat.pos_of_ne_zero hns.ne_zero)
      (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero T.E)) fun p hp => (hfac p hp).1
  · exact compare_discr (Nat.pos_of_ne_zero hns.ne_zero)
      (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero T.L)) fun p hp => (hfac p hp).2

end RootTower

def Realizes (n : ℕ) : Prop := ∃ T : RootTower, T.Realizes n

end BeyondBox.WeightedDiagonal
