module

public import BeyondBox.TwistFrames.Basic

/-!
# Assignment of projective roots to the logarithmic profiles
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections
open scoped Topology

variable {n : ℕ} {P : Type} {A B : ℤ} {J : Finset (Fin n)} {T : Profiles n P}

structure Labels (A B : ℤ) (J : Finset (Fin n)) (T : Profiles n P) where
  assign : ℕ → Root → P
  valid : ∀ u r, IsRoot A B u r → T.m (assign u r) = u
  weight : ∀ p, T.b p =
    (((rootSet A B (T.m p)).filter fun r => assign (T.m p) r = p).card:ℝ) / T.m p
  C : ℝ
  linear : ∀ (u : ℕ) (v : Vec), VPrim v → 0 < Q A B v → 0 < u →
    u^2 ∣ (Q A B v).natAbs → ∀ i ∈ J, (T.good (assign u (tag A B u v)) i:ℝ)^2 ≤ C * H v

variable (D : Labels A B J T)

def Labels.matches (p : P) (v : Vec) : Prop :=
  D.assign (T.m p) (tag A B (T.m p) v) = p

structure CensusData (D : Labels A B J T) (α η X C E : ℝ) where
  census : Census T Vec J α η X C E
  torsion : |2*countA A B α X - census.vectorCount| ≤ E
  window : ∀ p ∈ T.core J (4*α) η X, ∀ v, v ∈ census.window p ↔
    RealBox A B η (T.dilation X p) v ∧ sq A B v = T.m p ∧ D.matches p v

def Physical (D : Labels A B J T) (α : ℝ) : Prop :=
  ∃ C E : ℝ, 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ X in atTop,
    Nonempty (CensusData D α η X C E)

def Crowd (A B : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ Y : ℝ, 0 < Y → ∀ S : Finset Vec,
    (∀ v ∈ S, VPrim v ∧ H v ≤ Y ∧ q^2 ∣ (Q A B v).natAbs) →
      (S.card:ℝ) ≤ C * ((rootSet A B q).card:ℝ) * (1 + Y^2 / (q:ℝ)^2)

end BeyondBox.TwistFrames
