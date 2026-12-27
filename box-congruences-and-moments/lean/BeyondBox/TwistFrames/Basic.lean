module

public import BeyondBox.TwistAsymptotic.Bridge

/-!
# Primitive integer vectors and projective root labels
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections
open scoped Topology

abbrev Vec := ℤ × ℤ
abbrev Root := ℕ × ℕ

def VPrim (v : Vec) : Prop := v.1.natAbs.Coprime v.2.natAbs

def H (v : Vec) : ℝ := max |(v.1:ℝ)| |(v.2:ℝ)|

def G (A B : ℤ) (v : Vec) : ℤ := v.1^3 + A * v.1 * v.2^2 + B * v.2^3

def Q (A B : ℤ) (v : Vec) : ℤ := v.2 * G A B v

def sq (A B : ℤ) (v : Vec) : ℕ := squarePart (Q A B v)

def RealBox (A B : ℤ) (η U : ℝ) (v : Vec) : Prop :=
  VPrim v ∧ η^2 * U^4 < (Q A B v : ℝ) ∧ (Q A B v : ℝ) ≤ U^4 ∧ H v ≤ U / η

/-- The first coordinate is the divisor at infinity. The second is an
affine representative for the complementary modulus. -/
def IsRoot (A B : ℤ) (u : ℕ) (r : Root) : Prop :=
  0 < u ∧ r.1 ∣ u ∧ r.1.Coprime (u / r.1) ∧ r.2 < (u / r.1)^2 ∧
    (((u / r.1 : ℕ):ℤ)^2 ∣ (r.2:ℤ)^3 + A * r.2 + B)

def Span (u : ℕ) (r : Root) (v : Vec) : Prop :=
  ((r.1:ℤ)^2 ∣ v.2) ∧ (((u / r.1 : ℕ):ℤ)^2 ∣ v.1 - (r.2:ℤ)*v.2)

def rootSet (A B : ℤ) (u : ℕ) : Finset Root :=
  ((Icc 1 u) ×ˢ range (u^2)).filter (IsRoot A B u)

theorem root_mem {A B : ℤ} {u : ℕ} {r : Root} :
    r ∈ rootSet A B u ↔ IsRoot A B u r := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.2.1 h.1,Nat.le_of_dvd h.1 h.2.1⟩,
    mem_range.mpr (h.2.2.2.1.trans_le (Nat.pow_le_pow_left (Nat.div_le_self _ _) _))⟩

def tag (A B : ℤ) (u : ℕ) (v : Vec) : Root :=
  if h : ∃ r, IsRoot A B u r ∧ Span u r v then h.choose else (0,0)

def z : ℝ := ∏' p : ℕ, if p.Prime then 1 - 1/(p:ℝ)^2 else 1

def primFactor (u : ℕ) : ℝ := z * ∏ p ∈ u.primeFactors, (1+1/(p:ℝ))⁻¹

def Planar (A B : ℤ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ X : ℝ in atTop,
    ∀ (u : ℕ) (r : Root), IsRoot A B u r → (u:ℝ) ≤ X → ∀ U : ℝ, 0 < U → U ≤ X →
      ∀ S : Finset Vec, (∀ v, v ∈ S ↔ RealBox A B η U v ∧ Span u r v) →
        |(S.card:ℝ) - U^2 * volume.real (realWindow (realQ A B) η) / (u:ℝ)^2 *
          primFactor u| ≤ X^(lossExp η) * (1+U)

def RootBound (A B : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ u : ℕ, 0 < u →
    ((rootSet A B u).card:ℝ) ≤ C * (u:ℝ)^ε

end BeyondBox.TwistFrames
