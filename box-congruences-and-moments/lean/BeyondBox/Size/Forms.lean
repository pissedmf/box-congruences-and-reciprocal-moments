module

public import BeyondBox.Size.Constants

/-!
# The invariant bound for rational polynomials in derivative entries
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

open Jet

local instance : Module ℤ U.Limit := AddCommGroup.toIntModule _

variable {σ : Type*}

namespace Window

theorem mixed (s : Finset σ) (f : σ → U.Limit) (d : σ → ℕ)
    (h : ∀ j ∈ s, V.Short (d j) (f j)) :
    V.Short (∑ j ∈ s, d j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact V.one
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem form [CharZero U.Limit] (hg : U.Growing) (x : σ → U.Limit)
    (hx : ∀ j, V.Short 1 (x j)) (f : MvPolynomial σ ℚ) (hf : f.totalDegree ≤ a) :
    V.Short a (MvPolynomial.eval₂Hom (Rat.castHom U.Limit) x f) := by
  rw [f.as_sum,map_sum]
  apply Window.sum
  intro e he
  rw [MvPolynomial.eval₂Hom_monomial]
  have hh := mixed e.support (fun j => x j ^ e j) (fun j => e j)
    (fun j _ => ((hx j).pow (e j)).mono (by rw [mul_one]))
  exact ((V.rat hg _).mul hh).mono (by
    rw [zero_add]
    exact (MvPolynomial.le_totalDegree he).trans hf)

end Window

namespace Table

variable [CharZero U.Limit] (T : Table V) (J : Direction U.Limit)

theorem invariant (hg : U.Growing) (h : T.Realizes J) (hw : T.Wins W a)
    (f : MvPolynomial σ ℚ) (hf : f.totalDegree ≤ a)
    (x : Derivation ℤ U.Limit U.Limit → σ → U.Limit)
    (hx : ∀ B ∈ J.allowed, V.HasCost B J.X 1 → V.HasCost B J.Y 1 →
      ∀ j, V.Short 1 (x B j))
    (I : U.Limit)
    (hi : ∀ B ∈ J.allowed, MvPolynomial.eval₂Hom (Rat.castHom U.Limit) (x B) f =
      I * (B J.X)^W) : I = 0 := by
  apply T.vanish hg hw
  intro j
  obtain ⟨B,hB,he,h₁,h₂⟩ := h W j
  rw [← he,← hi _ hB]
  exact Window.form hg _ (hx B hB h₁ h₂) _ hf

end Table

end BeyondBox.Size
