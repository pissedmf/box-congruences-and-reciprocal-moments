module

public import BeyondBox.BranchFactors.Orbit
public import BeyondBox.BranchFactors.Precision

/-!
# Precision by descending equivariant bijections on geometric power charts
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [Fact p.Prime] {L J Γ τ V : Type*} [Field L] {E : ℕ}

/-- Operations on geometric points induced by conjugation. Only a family
of operations is used, so no group laws need to be specified. -/
structure Symmetries (A : PowerCharts L J E) (ι : ℚ_[p] →+* L) (Γ : Type*) where
  act : Γ → L →+* L
  fix : ∀ g z, act g (ι z) = ι z
  perm : Γ → J → J
  coeff : ∀ g j, A.c (perm g j) = act g (A.c j)
  index : ∀ g j, A.e (perm g j) = A.e j

namespace Symmetries

variable {A : PowerCharts L J E} {ι : ℚ_[p] →+* L} (D : Symmetries A ι Γ)

def Equivalent (x y : L) (hx : ∀ g, D.act g x = x) (hy : ∀ g, D.act g y = y) : Prop :=
  ∃ f : A.Fibre x → A.Fibre y, Bijective f ∧
    ∀ g a, f (A.conjugate (D.act g) (D.perm g) (D.coeff g) (D.index g) (hx g) a) =
      A.conjugate (D.act g) (D.perm g) (D.coeff g) (D.index g) (hy g) (f a)

theorem scale {x y u : L} (hx : ∀ g, D.act g x = x) (hy : ∀ g, D.act g y = y)
    (hu : ∀ g, D.act g u = u) (hu' : u ≠ 0) (he : y = u^E*x) :
    D.Equivalent x y hx hy := by
  subst y
  exact ⟨_,A.transport_bijective hu' x,fun g a =>
    A.equivariant (D.act g) (D.perm g) (D.coeff g) (D.index g) (hx g) (hu g) a⟩

def Related (z z' : ℚ_[p]) :=
  D.Equivalent (ι z) (ι z') (fun g => D.fix g z) (fun g => D.fix g z')

theorem related {z z' w : ℚ_[p]} (he : z' = w^E*z) (hw : ‖w‖ = 1) :
    D.Related z z' := by
  have hw' : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; exact zero_lt_one)
  exact D.scale _ _ (fun g => D.fix g w) ((map_ne_zero ι).mpr hw')
    (by rw [he,map_mul,map_pow])

end Symmetries

/-- The supplied analytic charts identify both fibres with the corresponding
disjoint unions of power equations. Descent of equivariant bijections to
isomorphism of the etale fibre algebras is the last input. -/
structure Atlas (p : ℕ) [Fact p.Prime] (τ V : Type*) (L : Type*) [Field L] (Γ : Type*) where
  ι : ℚ_[p] →+* L
  label : τ → V
  depth : τ → ℕ
  distance : τ → τ → ℝ
  bound : ℕ
  exponent : ℕ
  pos : 0 < exponent
  charts : ∀ x y, distance x y ≤ radius p bound → label x = label y ∨
    ∃ z z' : ℚ_[p], ‖z'-z‖ ≤ distance x y ∧ radius p (depth x + bound) ≤ ‖z‖ ∧
      ∃ (J : Type) (A : PowerCharts L J exponent) (D : Symmetries A ι Γ),
        D.Related z z' → label x = label y

namespace Atlas

variable (B : Atlas p τ V L Γ)

def toCharts : Charts p τ V where
  label := B.label
  depth := B.depth
  distance := B.distance
  bound := B.bound
  exponent := B.exponent
  pos := B.pos
  chart := by
    intro x y h
    rcases B.charts x y h with hxy|⟨z,z',hz,hd,_,_,D,hs⟩
    · exact Or.inl hxy
    · exact Or.inr ⟨z,z',hz,hd,fun _ he hu => hs (D.related he hu)⟩

theorem precision :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ x y,
      B.distance x y ≤ radius p (B.depth x + c) → B.label x = B.label y :=
  B.toCharts.precision

end Atlas

end BeyondBox.BranchFactors
