module

public import BeyondBox.Targets.Geometric
public import BoxMoments.Analysis.Energy

/-!
# The averaged count, completion kernel and analytic inputs
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

variable {q Q : ℕ} [NeZero q] [NeZero Q]

/-- Average over the target residues, with multiplicity in the side parameters. -/
def avg (a : ℤ) (H K : ℕ) (x y : ZMod q) : ℝ :=
  (∑ r ∈ segmentN K, ∑ u ∈ segmentN H, ∑ v ∈ segmentN H,
    if (a : ZMod q) * (x + u) * (y + v) = (r : ZMod q) then (1 : ℝ) else 0) / K

/-- Subtract the universal leading term, retaining the composite-modulus bias. -/
def disc (a : ℤ) (H K : ℕ) (x y : ZMod q) : ℝ :=
  avg a H K x y - (H : ℝ)^2 / q

/-- Fourier transform of the uniform probability measure on the target list. -/
def F (K : ℕ) (b : ZMod Q) : ℂ := progression (-b) K / K

/-- The unit-frequency coefficient after completing the two translated sides. -/
def C (a : ℤ) (K : ℕ) (n : ZMod Q) : ℂ :=
  ∑ b : (ZMod Q)ˣ, F K (b : ZMod Q) * char (-((a : ZMod Q)⁻¹ * n * (↑(b⁻¹) : ZMod Q)))

/-- The summand of conductor Q in the discrepancy modulo q. -/
def Dstar (q : ℕ) (a : ℤ) (H K : ℕ) (x y : ZMod Q) : ℂ :=
  (∑ h : ZMod Q, ∑ k : ZMod Q, progression h H * progression k H *
    C a K (h*k) * char (h*x + k*y)) / (q*Q : ℂ)

/-- Completed Fourier transform of the squared coefficients. -/
def R (a : ℤ) (K : ℕ) (t : ZMod Q) : ℂ :=
  ∑ n : ZMod Q, (‖C a K n‖ : ℂ)^2 * char (t*n)

/-- A uniform loss growing more slowly than every fixed positive power. -/
def Subpower (L : ℕ → ℝ) : Prop :=
  (∀ q : ℕ, 1 ≤ q → 1 ≤ L q) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, 1 ≤ q → L q ≤ D * (q : ℝ)^ε

/-- The translated box estimate, restricted to a unit target and sides at most m. -/
def BoxBound (L : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m], 1 < m → ∀ (c x y : ZMod m), IsUnit c →
    ∀ U V : ℕ, U ≤ m → V ≤ m →
      (((segmentN U ×ˢ segmentN V).filter fun p =>
        (x + p.1) * (y + p.2) = c).card : ℝ) ≤ L m * (1 + (U : ℝ)*V/m)

/-- Box hypothesis of C02. -/
def BH : Prop := ∃ L, Subpower L ∧ BoxBound L

/-- The ordinary complete Kloosterman sum. -/
def kloosterman (A B : ZMod Q) : ℂ :=
  ∑ x : (ZMod Q)ˣ, char (A * (x : ZMod Q) + B * (↑(x⁻¹) : ZMod Q))

/-- Classical Weil--Estermann bound as a named external input. -/
def WeilEstermann : Prop :=
  ∀ (m : ℕ) [NeZero m], 1 < m → ∀ A B : ZMod m,
    ‖kloosterman A B‖ ≤ (m.divisors.card : ℝ) * Real.sqrt m *
      Real.sqrt (Nat.gcd (Nat.gcd A.val B.val) m)

/-- Uniform interval estimate, with losses evaluated at a common upper modulus. -/
def ShortBound (L : ℕ → ℝ) (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ (q Q : ℕ) [NeZero Q], 1 < Q → Q ≤ q → ∀ (a : ℤ), IsCoprime a (Q : ℤ) →
    ∀ K : ℕ, 0 < K → ∀ (l : ℤ) (T : ℕ),
      (∑ n ∈ Ico l (l + T), ‖C a K (n : ZMod Q)‖^2) ≤
        L q * ((T : ℝ)*Q/K + E Q K)

def errorWeil (Q _K : ℕ) : ℝ := (Q : ℝ) * Real.sqrt Q

def errorBH (Q K : ℕ) : ℝ := (Q : ℝ) + (Q : ℝ)^2 / K^2

end BeyondBox.HyperCompletion
