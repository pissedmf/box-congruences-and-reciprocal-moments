module

public import BeyondBox.CommonFrequency.Intervals

/-!
# Signed correlation and the exceptional multiplier test
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

def apart (D : ℝ) (j l : ℕ) : ℂ := if D < |(j : ℝ)-l| then 1 else 0

def below (G : ℝ) (j : ℕ) : ℂ := if (j:ℝ) < G then 1 else 0

variable {Q : ℕ} [NeZero Q]

/-- The original signed pair sum, indexed by sites `(j,u)`. -/
def correlation (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ZMod Q)
    (D G : ℝ) (t : ZMod Q) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ s, (apart D i.1 j.1 * below G (i.1.gcd j.1)) *
    char (p i * t) * conj (char (p j * t))

/-- Arbitrary subsets of nonzero frequencies are allowed. -/
def signedBlock (s : Finset (ℕ × ℕ)) (z R L : ℕ) (F : Finset ℕ)
    (D G : ℝ) (b : ZMod Q) : ℂ :=
  (∑ k ∈ F, (↑(‖progression (k : ZMod Q) L‖ ^ 2) : ℂ) *
    correlation s (invPhase Q z k) D G b) / ((R : ℂ)^2 * Q^2)

def blockNorm (q g z a : ℕ) (x : Choice) (F : Finset ℕ) (D G : ℝ) : ℝ :=
  if h : q / g = 0 then 0 else
    have : NeZero (q/g) := ⟨h⟩
    ‖signedBlock (stratum q g z x.i x.n x.R) (z/g) x.R x.L F D G (a : ZMod (q/g))⁻¹‖

def signedFlags (q z H r K : ℕ) (B : ℝ) : Finset ℕ :=
  (range q).filter fun a => a.Coprime q ∧ ∃ g ∈ q.divisors, ∃ x : Choice,
    x.valid H r K ∧ ∃ F ⊆ Ico 1 (q/g), ∃ D G : ℝ, 0 ≤ D ∧ B < blockNorm q g z a x F D G

def signedBlacklist (q : ℕ) : Finset ℕ :=
  signedFlags q 0 ⌊(q:ℝ)^(0.64517:ℝ)⌋₊ ⌊(q:ℝ)^(0.29032:ℝ)⌋₊
    ⌊(q:ℝ)^(0.29034:ℝ)⌋₊ ((q:ℝ)^(0.2:ℝ)/2)


end BeyondBox.CommonFrequency
