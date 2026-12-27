module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.GroupWithZero.Hom
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Equivariant scaling of the power charts of a branched fibre
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.BranchFactors

variable {L J : Type*} [Field L] {E : ℕ}

/-- Disjoint power charts labelled by the geometric points over one branch point. -/
structure PowerCharts (L J : Type*) [Field L] (E : ℕ) where
  e : J → ℕ
  divides : ∀ j, e j ∣ E
  c : J → L

namespace PowerCharts

variable (A : PowerCharts L J E)

def Fibre (z : L) := {a : J × L // A.c a.1 * a.2 ^ A.e a.1 = z}

def transport (u z : L) (a : A.Fibre z) : A.Fibre (u^E * z) :=
  ⟨(a.val.1,u^(E/A.e a.val.1) * a.val.2),by
    dsimp
    rw [mul_pow,← pow_mul,Nat.div_mul_cancel (A.divides _),mul_left_comm,a.property]⟩

theorem transport_bijective {u : L} (hu : u ≠ 0) (z : L) :
    Bijective (A.transport u z) := by
  constructor
  · rintro ⟨⟨j,w⟩,hw⟩ ⟨⟨j',w'⟩,hw'⟩ h
    have hh := congrArg Subtype.val h
    simp only [transport,Prod.mk.injEq] at hh
    obtain ⟨rfl,he⟩ := hh
    have : w = w' := mul_left_cancel₀ (pow_ne_zero _ hu) he
    subst w'
    rfl
  · rintro ⟨⟨j,w⟩,hw⟩
    change A.c j * w ^ A.e j = u ^ E * z at hw
    refine ⟨⟨(j,w/u^(E/A.e j)),?_⟩,?_⟩
    · dsimp
      rw [div_pow,← pow_mul,Nat.div_mul_cancel (A.divides _),← mul_div_assoc,hw,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hu)]
    · apply Subtype.ext
      simp only [transport,Prod.mk.injEq,true_and]
      exact mul_div_cancel₀ _ (pow_ne_zero _ hu)

def conjugate {z : L} (σ : L →+* L) (f : J → J)
    (hc : ∀ j, A.c (f j) = σ (A.c j)) (he : ∀ j, A.e (f j) = A.e j)
    (hz : σ z = z) (a : A.Fibre z) : A.Fibre z :=
  ⟨(f a.val.1,σ a.val.2),by
    dsimp
    rw [hc,he,← map_pow,← map_mul,a.property,hz]⟩

/-- A single root fixed by every automorphism gives the same scale on
conjugate charts, including when their coefficients are not rational. -/
theorem equivariant {z u : L} (σ : L →+* L) (f : J → J)
    (hc : ∀ j, A.c (f j) = σ (A.c j)) (he : ∀ j, A.e (f j) = A.e j)
    (hz : σ z = z) (hu : σ u = u) (a : A.Fibre z) :
    A.transport u z (A.conjugate σ f hc he hz a) =
      A.conjugate σ f hc he (show σ (u^E*z) = u^E*z by rw [map_mul,map_pow,hu,hz])
        (A.transport u z a) := by
  apply Subtype.ext
  simp only [transport,conjugate,he,map_mul,map_pow,hu]

end PowerCharts

end BeyondBox.BranchFactors
