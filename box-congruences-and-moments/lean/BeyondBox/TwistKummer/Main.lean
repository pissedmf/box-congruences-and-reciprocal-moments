module

public import BeyondBox.TwistKummer.FormBridge
public import BeyondBox.TwistKummer.Providers
public import BeyondBox.TwistKummer.Torsion

/-!
# D06 estimates from the Box Moments fixed-pair Vojta formulation
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics BoxMoments.Geometry OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistKummer

open BeyondBox.RadicalBound

/-- Exactly the fixed pairs admitted by the existing Box Moments library. -/
def compatiblePairs := FixedPair.dataOf BoxMoments.Vojta.compatible

theorem truncated (v : TruncatedHeightInequality) : Truncated compatiblePairs :=
  (FixedPair.truncated_iff _).mpr (BoxMoments.Vojta.fixed_pairs v)

variable {V : Type*} {height : V → ℝ} {F k m : V → ℕ} {n : ℕ}

theorem square_estimates (M : Models height F n 2) (g : Growth height F n)
    (v : TruncatedHeightInequality) (hf : ∀ x, F x = k x * m x ^ 2) :
    BoxBound height (fun x ↦ m x) ∧ ShellBound height (fun x ↦ m x) ∧
      (4 < n → HighTail n height (fun x ↦ k x)) := by
  obtain ⟨hp, hd⟩ := M.estimates g v
  exact ⟨square_box g hd hf, square_shell g hd hf, high_tail g hd hp hf⟩

theorem quartic_estimate (M : Models height F 4 2) (g : Growth height F 4)
    (v : TruncatedHeightInequality) (hf : ∀ x, F x = k x * m x ^ 2)
    {a b ε : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (he : 0 < ε) {S : ℝ → Finset V}
    (hS : ∀ᶠ X in atTop, ∀ x ∈ S X, (k x : ℝ) ≤ X ∧ height x ≤ b * X ^ a) :
    (fun X ↦ ((S X).card : ℝ)) =O[atTop] fun X ↦ X ^ (1/2+ε) :=
  quartic g (M.estimates g v).2 hf ha hb he hS

variable {E I : Type*} [AddCommGroup E] [Fintype I] [Nonempty I]
  {e : Evaluation E} {A B : ℤ} {positive : Bool}
  {canonical : ℤ → ℚ → ℚ → ℝ} {c : ℝ}

theorem twist_support (G : Geometry compatiblePairs A B I e) (v : TruncatedHeightInequality)
    (hc : 0 < c) (hh : HeightComparison A B canonical)
    {R : ℝ → Finset (Points (cubic A B) I)} (ht : Tests e positive canonical c R) :
    Supported (fun X ↦ (R X).image Points.d)
      (fun t : Admissible e (cubic A B) I positive ↦ fun X ↦
        ((R X).filter (Uses t)).image Points.d) :=
  support_twists G (truncated v) hc hh ht

theorem pair_support (G : Geometry compatiblePairs A B Unit e) (v : TruncatedHeightInequality)
    (hc : 0 < c) (hh : HeightComparison A B canonical)
    {R : ℝ → Finset (Points (cubic A B) Unit)} (ht : Tests e positive canonical c R) :
    Supported R (fun t : Admissible e (cubic A B) Unit positive ↦ fun X ↦ (R X).filter (Uses t)) :=
  support_pairs G (truncated v) hc hh ht

variable {h : 4*A^3 + 27*B^2 ≠ 0}

theorem fixed_twists (G : Inputs compatiblePairs h I) (v : TruncatedHeightInequality)
    (positive : Bool) (hc : 0 < c) :
    Supported (fun X ↦ (tuples h I positive c X).image Points.d)
      (fun t : Admissible (Geometric.evaluate h) (cubic A B) I positive ↦ fun X ↦
        ((tuples h I positive c X).filter (Uses t)).image Points.d) :=
  G.twists (truncated v) positive hc

theorem fixed_pairs (G : Inputs compatiblePairs h Unit) (v : TruncatedHeightInequality)
    (positive : Bool) (hc : 0 < c) :
    Supported (tuples h Unit positive c)
      (fun t : Admissible (Geometric.evaluate h) (cubic A B) Unit positive ↦ fun X ↦
        (tuples h Unit positive c X).filter (Uses t)) :=
  G.pairs (truncated v) positive hc

end BeyondBox.TwistKummer
