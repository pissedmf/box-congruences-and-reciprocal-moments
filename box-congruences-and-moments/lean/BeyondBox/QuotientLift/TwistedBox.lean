module

public import BeyondBox.QuotientLift.Trial
public import BeyondBox.QuotientLift.Denominator

/-!
# Prescribed quotients via the explicit twisted quintic
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Filter NumberField FieldProducts OAI.NumberTheory.Vojta

namespace Problem

variable {G J I : Type*} [Group G] [Group J] [Finite I] (P : Problem G J I)
variable {L : Arithmetic P.data.π P.q}

/-- The weighted-model and local arithmetic inputs to the prescribed-sign
construction. The integral output equals a fixed multiple of the twisted
branch form at the triple. Actions, signs, counting and full image are
derived from this data. -/
structure TwistedBox (T : Places P.chart L P.K) (u : P.Orbit) where
  d : SignClass P.chart u
  scale : Qbar
  triple : WeightedDiagonal.Point (Module.finrank ℚ (P.K u)) → P.Trial u
  Z : WeightedDiagonal.Point (Module.finrank ℚ (P.K u)) → 𝓞 (P.K u)
  lo : ℝ
  hi : ℝ
  c₁ : ℝ
  c₂ : ℝ
  lp : 0 < lo
  cp : 0 < c₁
  dp : 0 < c₂
  model : WeightedDiagonal.ParameterBox Z
    (fun z ↦ Ideal.absNorm (principal (P.K u) z)) c₁ c₂
  good : ∀ᶠ H : ℝ in atTop, ∀ t ∈ model.B H,
    (∀ φ : P.K u →+* ℂ, lo * H ^ 9 ≤ ‖φ (Z t)‖ ∧ ‖φ (Z t)‖ ≤ hi * H ^ 9) ∧
    P.embed u (Z t) = scale * (triple t).value d ∧ (triple t).D ≠ 0 ∧
    T.Residues u (principal (P.K u) (Z t)) ((triple t).polynomial d) model.sieve t

variable {P}

def TwistedBox.toOrbitBox {T : Places P.chart L P.K} {u : P.Orbit}
    (B : P.TwistedBox T u) : OrbitBox (P.K u) (T.admissible u) where
  c := B.c₁
  d := B.c₂
  lo := B.lo
  hi := B.hi
  cp := B.cp
  dp := B.dp
  lp := B.lp
  R := B.Z
  model := B.model
  good := by
    filter_upwards [B.model.size,B.good] with H hs hg
    intro t ht hc
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hg t ht
    have hz := (hs t ht).2.1
    exact ⟨h₁,(B.triple t).admissible B.d hz h₂ h₃ h₄ hc⟩

variable [Nonempty I] [Finite G] (P) (R : Ramification G P.q)
variable (T : Places P.chart (R.arithmetic P.data.π) P.K)

/-- Synthesis lines 2456–2461. The count is over actual isomorphism classes
of Galois fields with the fixed quotient in the common closure. -/
theorem twisted_lower (v : TruncatedHeightInequality)
    (B : ∀ u, P.TwistedBox T u) :
    FieldLower (fieldCount (IsFixed P.proj P.q)) (10 / (9 * (Nat.card G : ℝ)))
      (Nat.card P.Orbit - 1) :=
  P.lower R T v (fun u ↦ (B u).toOrbitBox)

end Problem
end BeyondBox.QuotientLift
