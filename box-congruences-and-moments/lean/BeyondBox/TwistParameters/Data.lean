module

public import BeyondBox.TwistParameters.Sieve

/-!
# Data for square-part sieving in a varying family of regions
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistParameters

/-- One angular sector and one admissible residue class. The finite labels encode
nonzero integer vectors before imposing primitivity. The content is their gcd.
The area is the physical area divided by the square of the original modulus. -/
structure Tile where
  points : Finset ℕ
  content : ℕ → ℕ
  modulus : ℕ
  area : ℝ

namespace Tile

def multiples (R : Tile) (d : ℕ) : ℝ :=
  ∑ v ∈ R.points, if d ∣ R.content v then (1 : ℝ) else 0

def primitive (R : Tile) : ℝ :=
  ∑ v ∈ R.points, if R.content v = 1 then (1 : ℝ) else 0

def expected (R : Tile) (d : ℕ) : ℝ :=
  if d.Coprime R.modulus then R.area / (d : ℝ)^2 else 0

/-- The unrenormalized local measure including primitivity. -/
def main (R : Tile) : ℝ := ∑' d, mob d * R.expected d

/-- Ordinary lattice discrepancy suffices. The coprime restriction is the
compatibility condition for combining the congruence with the content test. -/
structure Regular (R : Tile) (P C : ℝ) : Prop where
  nonzero : ∀ v ∈ R.points, 0 < R.content v
  bounded : ∀ v ∈ R.points, (R.content v : ℝ) ≤ P
  area_bound : |R.area| ≤ C * P^2
  discrepancy : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ P →
    |R.multiples d - R.expected d| ≤ C * (1 + P / d)

end Tile

/-- Sector and admissible residue classes for a single divisibility test.
The number of such classes may increase polynomially in the resolution. -/
def Tiling (count area P C size : ℝ) : Prop :=
  ∃ (cells : Finset ℕ) (tile : ℕ → Tile), (cells.card : ℝ) ≤ size ∧
    (∀ i ∈ cells, (tile i).Regular P C) ∧
    count = ∑ i ∈ cells, (tile i).primitive ∧
    area = ∑ i ∈ cells, (tile i).main

/-- For a fixed cover, the mass of the stratum with exact square part t and
the integral of the desired real area over that stratum (with index t).
For the slack count this integral is the mass times V times t^(4/n). -/
structure Strata where
  mass : ℕ → ℝ
  integral : ℕ → ℝ
  cap : ℝ
  sector : ℝ
  cap_pos : 0 < cap
  sector_pos : 0 < sector
  zero : mass 0 = 0
  nonneg : ∀ t, 0 ≤ mass t
  support : ∃ t, 0 < mass t
  density : ∀ t : ℕ, 0 < t → mass t ≤ cap * (t : ℝ) ^ (-31/16 : ℝ)
  lower : ∀ t, sector * mass t ≤ integral t
  upper : ∀ t, |integral t| ≤ cap * mass t * (t : ℝ) ^ (3/4 : ℝ)

def Strata.constant (D : Strata) : ℝ := ∑' t, D.integral t

/-- The area integral on stratum t of the bracket for candidate s. Away from
the diagonal only growth matters. On the diagonal an extra 1/12 of a power of
t relative to the worst (degree six) volume suffices for the slack cutoff. -/
structure Approx (D : Strata) (g : ℕ → ℕ → ℝ) (L θ : ℝ) : Prop where
  bound : ∀ s t : ℕ, s ∣ t → |g s t| ≤ D.cap * D.mass t * (t : ℝ) ^ (3/4 : ℝ)
  diagonal : ∀ t : ℕ, (t : ℝ) ≤ L →
    |g t t - D.integral t| ≤ D.cap * D.mass t * (t : ℝ) ^ (3/4 : ℝ) * L ^ (-θ)

def bit (p : Prop) : ℝ := if p then 1 else 0

def block {V : Type*} (B : Finset V) (part : V → ℕ) (f : ℕ → V → Prop)
    (e : ℕ × ℕ) : ℝ :=
  ∑ v ∈ B, if e.1 * e.2 ∣ part v then bit (f e.1 v) else 0

def weight (g : ℕ → ℕ → ℝ) (e : ℕ × ℕ) : ℝ :=
  ∑' t : ℕ, if e.1 * e.2 ∣ t then g e.1 t else 0

/-- At resolution L, each single divisibility test can be tiled with uniform
complexity. Brackets are imposed before applying any signed weights. -/
structure Window {V : Type*} (D : Strata) (height : V → ℝ) (part : V → ℕ)
    (accepted bad : Finset V) (X β L P A θ C κ : ℝ) where
  box : Finset V
  pass : Bool → ℕ → V → Prop
  volume : Bool → ℕ → ℕ → ℝ
  size : ∀ v ∈ box, height v ≤ P
  positive : ∀ v ∈ box, 0 < part v
  growth : ∀ v ∈ box, (part v : ℝ) ≤ X ^ A
  cover : ∀ v ∈ accepted, height v ≤ P → v ∈ box
  inner : ∀ v ∈ box, v ∉ bad → pass false (part v) v → v ∈ accepted
  outer : ∀ v ∈ box, v ∉ bad → v ∈ accepted → pass true (part v) v
  approx : ∀ b, Approx D (volume b) L θ
  regions : ∀ b, ∀ e ∈ cuts L, Tiling (block box part (pass b) e)
    (X ^ β * weight (volume b) e) P C (C * L ^ κ)

/-- Box version of the dyadic radical bound, with no assumptions on a
particular truncation. -/
def SquareBound {V : Type*} (height : V → ℝ) (part : V → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 1 ≤ H → 1 ≤ Y →
    ∀ S : Finset V, (∀ v ∈ S, height v ≤ H ∧ Y ≤ (part v : ℝ)) →
      (S.card : ℝ) ≤ C * H ^ ε * (1 + H^2 / Y)

open Filter Asymptotics

/-- Inputs for one orbit of covers, after transporting all the height tests.
The bad vectors account for finite specialization exceptions. -/
structure ParameterData {V : Type*} (accepted : ℝ → Finset V)
    (height : V → ℝ) (β : ℝ) where
  bad : Finset V
  part : V → ℕ
  strata : Strata
  A : ℝ
  θ : ℝ
  κ : ℝ
  C : ℝ
  margin : ℝ
  exponent : 0 < β
  growth : 0 < A
  regularity : 0 < θ ∧ θ ≤ 1/16
  complexity : 0 ≤ κ
  cost : 0 < C
  margin_pos : 0 < margin
  squares : SquareBound height part
  high : ∀ ξ : ℝ, 0 < ξ → ∃ η : ℝ, 0 < η ∧
    (fun X : ℝ => (((accepted X).filter fun v => X ^ (β/2 + ξ) < height v).card : ℝ))
      =O[atTop] (fun X => X ^ (β - η))
  windows : ∀ δ : ℝ, 0 < δ → δ ≤ margin → ∀ᶠ X in atTop,
    Nonempty (Window strata height part (accepted X) bad X β (X ^ δ)
      (X ^ (β/2 + δ/4)) A θ C κ)

end BeyondBox.TwistParameters
