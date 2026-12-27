module

public import BeyondBox.PlaneDeformation.Frame
public import BeyondBox.PlaneDeformation.Unmarked

/-!
# The graph of a plane equation after restriction
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Asymptotic Geometry Support SupportModels Principal

variable {D : Index → Type} [∀ i, Fintype (D i)] {d E N r : ℕ}
  {S : Scale} {V : Fibre S (Σ i, D i)} {B : SupportModels.Base V}
  {G : B.Chart r (Slots D d)} {pairs : FixedPair → Prop}
  {R : Relative.Resolution pairs G} {T : Relative.Coordinates R.B}
  {I : Ideals R E N} {θ μ : Index → ℝ} {n : Index → ℕ} {δ : ℝ}
  {C : Type} [AddCommGroup C] [Module ℝ C] {P : Polarization.Models C}
  {M : Machine R P} {z : ℝ} {X : C}

namespace Restriction

open Pullbacks MapSpaces

variable {c : Sections.Dual R.B.dim} {Q : Pullbacks.Spread R T c} {e : ℕ}

def slot (B : SupportModels.Base V) (i : Slots D d) :
    Relative.Base B.D (Slots D d) := .inr i

abbrev F₀ (I : Ideals R E N) (Q : Pullbacks.Spread R T c) := Q.pull.eff I.Z.F

abbrev B₀ (I : Ideals R E N) (Q : Pullbacks.Spread R T c) := Q.pull.eff I.bad

structure Charts (I : Ideals R E N) (Q : Pullbacks.Spread R T c)
    (n : Index → ℕ) (θ μ : Index → ℝ) (e : ℕ) where
  family : Pullbacks.Family Q I.Z.F e
  graph : ∀ j, family.Graph (I.Z.Z (some j)) (fun y =>
    MvPolynomial.eval (affine (family.M.z y ∘ slot B) (family.M.x y j))
      (poly (family.M.z y ∘ slot B)))
  lens : Digits.Lens Q.U (slot B) (F₀ I Q) (B₀ I Q)
    (Original.exponent Q.field e) N E n θ μ

theorem vanishes (A : Charts I Q n θ μ e) : Digits.Vanishes A.family.common (slot B) :=
  fun y j p => A.family.below (Relative.minimum_le I.Z.Z (some j)) (A.graph j) y p

def Measures (M : Machine R P) (X : C) (z : ℝ) (c : Sections.Dual R.B.dim) :=
  ∀ a, z * P.power X (M.pull a) = c (R.B.classes a)

theorem initial (Q : Pullbacks.Spread R T c) (hc : Measures M X z c) :
    z * P.power X (M.initial T) = Q.U.profile.degree := by
  rw [← Q.initial,Machine.initial,map_add,map_smul,smul_eq_mul,mul_add,
    mul_left_comm z 2,hc,hc,Relative.Coordinates.initial,map_add,map_smul,smul_eq_mul,
    Machine.shared,map_sum]

theorem degree (I : Ideals R E N) (Q : Pullbacks.Spread R T c)
    (hc : Measures M X z c) (δ : ℝ) :
    z * P.power X (M.principal T I.Z (Height.weight Index δ)) =
      Q.U.profile.degree + (1 + r*(2:ℝ)*δ)*Poles.Curve.degree (F₀ I Q) := by
  simp only [F₀,Machine.principal,map_add,map_smul,smul_eq_mul,mul_add,
    mul_left_comm z (1 + _),initial Q hc,Height.weight,Index,Fintype.card_fin,
    Nat.cast_ofNat,mul_assoc]
  rw [hc I.Z.F,Q.degree _ I.Z.nonnegative]

theorem comparison (H : Settings d θ δ) (I : Ideals R H.E H.N)
    (Q : Pullbacks.Spread R T c) (A : Charts I Q n θ μ e)
    (hc : Measures M X z c) (he : H.E < Q.field.p)
    (hq : H.E ≤ Original.exponent Q.field e) :
    -Contact.overhead r 2 (F₀ I Q).support.card n (Marking.overhead Q.U.profile) ≤
      (Q.field.p:ℝ)^(Q.field.b*e) *
      (z * P.power X (M.principal T I.Z (Height.weight Index δ))) + Contact.cost r n μ := by
  rw [degree I Q hc]
  have ht := Digits.cost A.family.common H A.lens (vanishes A) he (Original.positive _ _) hq
  simpa only [Original.exponent,Nat.cast_pow] using ht

end Restriction

end BeyondBox.PlaneDeformation
