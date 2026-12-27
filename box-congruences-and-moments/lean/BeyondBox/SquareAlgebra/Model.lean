module

public import BeyondBox.SquareAlgebra.Differentials
public import BeyondBox.SquareAlgebra.Coordinates
public import BeyondBox.SquareAlgebra.Counting

/-!
# The geometric inputs for the repetition argument
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron Filter Real MvPolynomial

variable {s : ℕ}

abbrev Tuple (s : ℕ) := Slot s → ℚ
abbrev Equations (s : ℕ) := MvPolynomial (Slot s) ℚ

def point (x : Fin s → Triple) : Tuple s := fun i => axis i.2 (x i.1)

def branchAt (i : Fin s) : Equations s := F (X (i,false)) (X (i,true))

theorem eval_branchAt (i : Fin s) (t : Tuple s) :
    eval t (branchAt i) = F (t (i,false)) (t (i,true)) := by
  simp [branchAt, F, F₀, F₁, F₂, map_ofNat]

theorem aeval_branchAt {K : Type*} [Field K] [CharZero K] (i : Fin s) (z : Slot s → K) :
    aeval z (branchAt i) = F (z (i,false)) (z (i,true)) := by
  simp [branchAt, F, F₀, F₁, F₂, map_ofNat]

def Hits (x : Triple) (p : ℕ) : Prop := (p : ℤ) ∣ R x.1 x.2.1 x.2.2

/-- Heights of a fixed model on a dense open of one prime component.
The rational point comparison is imposed on the whole box, with no
requirement of a common squarefree part. -/
structure Chart (ok : ℝ → Triple → Prop) (I : Ideal (Equations s)) where
  K : Type
  [instField : Field K]
  [instCharZero : CharZero K]
  z : Slot s → K
  generic : ∀ P : Equations s, aeval z P = 0 ↔ P ∈ I
  canonical : Tuple s → ℝ
  ample : Tuple s → ℝ
  pole : Tuple s → ℝ
  counting : Tuple s → ℝ
  coordinate : Tuple s → Fin s → ℝ
  comparison : Equations s
  dense : comparison ∉ I
  B : ℝ
  compare : ∀ᶠ H : ℝ in atTop, ∀ x : Fin s → Triple, (∀ i, ok H (x i)) →
    I ≤ RingHom.ker (eval (point x)) → eval (point x) comparison ≠ 0 →
      (∀ i, log H - B ≤ coordinate (point x) i) ∧
      pole (point x) ≤ B ∧ ample (point x) ≤ B * log H + B ∧
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ ∃ i, Hits (x i) p) ∧
        counting (point x) ≤ (∑ p ∈ P, log p) + B
  /-- Effective divisor inequality applied to the top wedge of independent
  pullbacks, with pole height recorded separately. -/
  exterior : ∀ e : ℕ, ∀ a : Fin e → Slot s, Function.Injective a →
    LinearIndependent K (forms z ∘ a) →
    Submodule.span K (Set.range (forms z ∘ a)) = Submodule.span K (Set.range (forms z)) →
    ∃ Q ∉ I, ∃ c : ℝ, ∀ t : Tuple s,
      I ≤ RingHom.ker (eval t) → eval t Q ≠ 0 →
      2 * (∑ j, coordinate t (a j).1) ≤ canonical t + pole t + c

/-- Rational-point truncation on a fixed resolved chart, pulled back to its
domain of definition. Positive reciprocal integers suffice as errors. -/
def Truncated {ok : ℝ → Triple → Prop} {I : Ideal (Equations s)} (m : Chart ok I) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ Q ∉ I, ∃ c : ℝ, ∀ t : Tuple s, I ≤ RingHom.ker (eval t) →
    eval t Q ≠ 0 → m.canonical t ≤ m.counting t + (N : ℝ)⁻¹ * m.ample t + c

/-- Required only for powers with strict slope margin. When a prime component
is not geometrically integral its rational points may be confined to a proper
closed subset instead. The bound C on individual square divisors need not
enter any geometric constant. -/
def Models (ok : ℝ → Triple → Prop) (κ _C : ℝ) : Prop :=
  ∀ s : ℕ, 0 < s → 10 < (2 - κ) * s → ∀ I : Ideal (Equations s), I.IsPrime →
    (∀ i, branchAt i ∉ I) →
    (∃ Q ∉ I, ∀ t : Tuple s, I ≤ RingHom.ker (eval t) → eval t Q = 0) ∨
    ∃ m : Chart ok I, Truncated m

end BeyondBox.SquareAlgebra
