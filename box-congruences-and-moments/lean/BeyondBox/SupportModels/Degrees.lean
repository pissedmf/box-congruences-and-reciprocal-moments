module

public import BeyondBox.SupportModels.Restrictions
public import BeyondBox.SupportModels.Amplification
public import BeyondBox.SupportModels.MainClass

/-!
# Restricting the principalized ideal and reading the main degree
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

section Loss

open BeyondBox.BaseCase

variable {J ι : Type*} [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] {Λ : Finset (J → ℕ)}
  {S : Scale} {V : Fibre S (Σ j, D j)} {L : Layout ι W Λ}
  {B : Base V} {r K N : ℕ} {G : B.Chart r (L.Slots D)}
  {pairs : FixedPair → Prop}


namespace Restrict

open Relative Pullbacks

variable [Fintype J] {R : Resolution pairs G} {T : Coordinates R.B}
  {Y : Congruence.Ideals L B R T K N} {c : Sections.Dual R.B.dim}
  {Q : Pullbacks.Spread R T c} {θ μ : J → ℝ}

namespace Good

open Congruence

variable (h : Good Y Q)

abbrev D₀ (Y : Congruence.Ideals L B R T K N) (Q : Pullbacks.Spread R T c) :=
  Q.pull.eff Y.Z.F

abbrev E₀ (Y : Congruence.Ideals L B R T K N) (Q : Pullbacks.Spread R T c) :=
  Q.pull.eff (Relative.residual Y.Z.F (Y.A.allowance K N))

theorem lower (p j) (b : ↥(Witness.tests L.Γ K)) :
    ↑(MapSpaces.Paths.J h.observation.h K p j) ≤ orders L Q p j b := by
  rw [shift,MapSpaces.Paths.J,WithTop.coe_add]
  exact add_le_add (Relative.least_le _ (MapSpaces.Paths.detected h.observation.h K j)
    b.val b.property) le_rfl

theorem attained (p j) :
    ∃ b : ↥(Witness.tests L.Γ K), orders L Q p j b =
      ↑(MapSpaces.Paths.J h.observation.h K p j) := by
  obtain ⟨b,hb,hn,he⟩ := Relative.attained (Q.U.C.place p)
    (MapSpaces.Paths.detected h.observation.h K j)
  refine ⟨⟨b,hb⟩,?_⟩
  rw [shift,MapSpaces.Paths.J,WithTop.coe_add]
  exact congrArg₂ (· + ·) (((Q.U.C.place p).coe hn).symm.trans
    (congrArg (fun z : ℤ => (z : WithTop ℤ)) he)) rfl

theorem common (p) :
    Q.pull.ord p (Y.Z.F ⊓ Y.A.allowance K N) =
      min (Q.pull.ord p Y.Z.F) ((N:ℤ) * MapSpaces.Paths.allowance h.observation.h K p) := by
  obtain ⟨G⟩ := h.ideal p
  have hp := Q.pull.read (Orders.pos L T) p
  rw [total_poles] at hp
  rw [Restrict.minimum (Q.U.T p) (MapSpaces.Paths.J h.observation.h K p)
    (h.lower p) (h.attained p) G,← hp,MapSpaces.Paths.allowance,Nat.cast_add,Nat.cast_sum]
  have he (j) := Int.toNat_of_nonneg (MapSpaces.Paths.effective h.observation.h K p j)
  simp only [he]
  rfl

theorem corrected (p) :
    E₀ Y Q p = D₀ Y Q p - N * MapSpaces.Paths.allowance h.observation.h K p := by
  have hs : (Q.pull.eff Y.Z.F p:ℤ) = Q.pull.ord p Y.Z.F := Q.pull.read Y.Z.nonnegative p
  rw [E₀,D₀,Q.pull.atPoint,Relative.residual,map_sub,h.common,← Nat.cast_mul]
  omega

theorem amount (e j) (i : Fin (D₀ Y Q).support.card) :
    (h.observation.site (D₀ Y Q) K N e j).data.residual N i =
      MapSpaces.Original.exponent Q.field e * E₀ Y Q (MapSpaces.marks (D₀ Y Q) i) := by
  let q := MapSpaces.Original.exponent Q.field e
  let p := MapSpaces.marks (D₀ Y Q) i
  change q * D₀ Y Q p - N * (q * MapSpaces.Paths.allowance h.observation.h K p) = q * E₀ Y Q p
  rw [h.corrected,Nat.mul_sub,mul_left_comm N q]

end Good

end Restrict

end Loss

section Raw

open BeyondBox.BaseCase

variable {J ι : Type*} [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] {Λ : Finset (J → ℕ)}
  {S : Scale} {V : Fibre S (Σ j, D j)} {L : Layout ι W Λ}
  {B : Base V} {r K N : ℕ} {G : B.Chart r (L.Slots D)}
  {pairs : FixedPair → Prop}


namespace Restrict

open Relative Pullbacks

variable [Fintype J] {R : Resolution pairs G} {T : Coordinates R.B}
  {Y : Congruence.Ideals L B R T K N} {c : Sections.Dual R.B.dim}
  {Q : Pullbacks.Spread R T c} {θ μ : J → ℝ}

open Good

variable {h : Good Y Q} {e : ℕ} {n : J → ℕ}

/-- The family is taken before fixing base, boundary or contact. The
data about the modified bundle are required only at the initial map. -/
structure Charts (h : Good Y Q) (θ μ : J → ℝ) (n : J → ℕ) (e : ℕ) where
  family : Pullbacks.Family Q Y.Z.F e
  graph : ∀ j a, family.Graph (Y.Z.Z (some (j,a))) (fun y =>
    Cluster.value (family.M.z y ∘ index L B) a
      ((expression L B).apply (family.M.z y) (family.M.x y j)))
  frames : ∀ j, h.affine.MarkedFrame (D₀ Y Q) K N e θ μ n j (fun p =>
    MapSpaces.Original.exponent Q.field e * E₀ Y Q (MapSpaces.marks (D₀ Y Q) p))

namespace Charts

variable (A : Charts h θ μ n e)

theorem divides : Curve.Observed.Divides A.family.common h.observation :=
  fun y j a p => A.family.below (Relative.minimum_le Y.Z.Z (some (j,a)))
    (A.graph j a) y p

def frame (j : Fin r) : h.affine.MarkedFrame (D₀ Y Q) K N e θ μ n j
    ((h.observation.site (D₀ Y Q) K N e j).data.residual N) := by
  exact Eq.mp (congrArg (fun t => h.affine.MarkedFrame (D₀ Y Q) K N e θ μ n j t)
    (funext (h.amount e j)).symm) (A.frames j)

def amplified := Curve.Observed.amplified A.family.common (h.affine.evaluation A.frame) A.divides

end Charts

variable {C : Type} [AddCommGroup C] [Module ℝ C] {P : Polarization.Models C}
  {M : Machine R P} {z : ℝ} {X : C} {δ : ℝ}

def Measures (M : Machine R P) (X : C) (z : ℝ) (c : Sections.Dual R.B.dim) :=
  ∀ a, z * P.power X (M.pull a) = c (R.B.classes a)

theorem initial (Q : Pullbacks.Spread R T c) (hc : Measures M X z c) :
    z * P.power X (M.initial T) = Q.U.profile.degree := by
  rw [← Q.initial,Machine.initial,map_add,map_smul,smul_eq_mul,mul_add,
    mul_left_comm z 2,hc,hc,Relative.Coordinates.initial,map_add,map_smul,smul_eq_mul,
    Machine.shared,map_sum]

theorem degree (Y : Congruence.Ideals L B R T K N) (Q : Pullbacks.Spread R T c)
    (hc : Measures M X z c) (δ : ℝ) :
    z * P.power X (M.principal T Y.Z (Height.weight ι δ)) =
      Q.U.profile.degree + (1 + r*(Fintype.card ι:ℝ)*δ)*Poles.Curve.degree (D₀ Y Q) := by
  simp only [D₀,Machine.principal,map_add,map_smul,smul_eq_mul,mul_add,
    mul_left_comm z (1 + _),initial Q hc,Height.weight,mul_assoc]
  rw [hc Y.Z.F,Q.degree _ Y.Z.nonnegative]

end Restrict

end Raw

end BeyondBox.SupportModels
