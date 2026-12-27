module

public import BeyondBox.SquareAlgebra.Exclusion

/-!
# Bounded repetitions of a common remainder with varying square divisor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron Filter MvPolynomial

/-- D05, Proposition on uniform control of repetitions, conditional on the
geometric and truncated height comparisons in `Models`. The proof needs no
squarefreeness once the comparison hypotheses are available. -/
theorem uniform_repetitions {κ C : ℝ} {ok : ℝ → Triple → Prop} (hκ : κ < 2)
    (hC : 0 < C) (hd : ∀ H x, ok H x → 0 < x.1)
    (hp : ∀ H x, ok H x → IsCoprime x.1 x.2.1)
    (hR : ∀ H x, ok H x → 0 < -R x.1 x.2.1 x.2.2 ∧
      ((-R x.1 x.2.1 x.2.2 : ℤ) : ℝ) ≤ 7200 * H ^ 9)
    (hm : Models ok κ C) :
    ∃ K : ℕ, ∀ᶠ H : ℝ in atTop, ∀ n : ℕ, ∀ S : Finset Triple,
      (∀ x ∈ S, ok H x ∧ ∃ q : ℕ, (q : ℝ) ≤ C * H ^ κ ∧
        -R x.1 x.2.1 x.2.2 = (n : ℤ) * (q : ℤ)^2) → S.card ≤ K := by
  obtain ⟨s, hs, hsl⟩ := large_power hκ
  obtain ⟨P, hP, hu⟩ := projected_relation _ _ (power_exclusion hC hd hR hm hs hsl false)
  obtain ⟨Q, hQ, hv⟩ := projected_relation _ _ (power_exclusion hC hd hR hm hs hsl true)
  refine ⟨P.totalDegree * Q.totalDegree, ?_⟩
  filter_upwards [hu, hv] with H hu hv n S hS
  have hpow (x : Fin s → Triple) (hx : ∀ i, x i ∈ S) : Powers s ok κ C H (point x) := by
    choose q hq he using fun i => (hS (x i) (hx i)).2
    exact ⟨x, n, q, ⟨fun i => (hS _ (hx i)).1, hq, he⟩, rfl⟩
  apply (triple_card S (fun x hx => hd H x (hS x hx).1) (fun x hx => hp H x (hS x hx).1)).trans
  exact Nat.mul_le_mul
    (axis_card S false hP fun x hx => hu (point x) (hpow x hx))
    (axis_card S true hQ fun x hx => hv (point x) (hpow x hx))

end BeyondBox.SquareAlgebra
