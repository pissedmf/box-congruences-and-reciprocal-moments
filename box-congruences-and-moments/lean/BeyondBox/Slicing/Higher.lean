module

public import BeyondBox.Slicing.Common

/-!
# The common-grid inequality in arbitrary dimension

With dimension n+1, the exponents are n + ε for a nonlinear
boundary and n + 1/d + ε in general. All constants are independent
of the prime. Selection, additive growth, exceptional slices and
all small characteristics are accounted for.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Slicing

open scoped Pointwise

variable {p k m n r : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} {B C H : ℝ}
  {E : Finset (Fin 2 → ZMod p)} {linear : Bool}

variable {ι : Type*} [Fintype ι] {T : Finset (ZMod p)}
  {X : Finset (ι → ZMod p)} {D ε A Z : ℝ} {J b q : ℕ}

abbrev Coord (n : ℕ) := Fin n ⊕ Fin 2

def change (e : Coord n × Coord n ≃ Fin q) (u : Fin q → Fin (b+1))
    (z : Coord n → ZMod p) (i : Coord n) : ZMod p :=
  lin (fun j => u (e (i,j))) z

/-- A bounded generic avoidance test for the projection parameters,
with the geometric data on the open locus. -/
def Charts (T : Finset (ZMod p)) (X : Finset (ι → ZMod p)) (q b n k d r J : ℕ)
    (linear : Bool) (D : ℝ) (π : (ι → ZMod p) → Coord n → ZMod p) : Prop :=
  ∃ (e : Coord n × Coord n ≃ Fin q) (Q : MvPolynomial (Fin q) (Curves.Closure p)), Q ≠ 0 ∧ Q.totalDegree ≤ b ∧
    ∀ u : Fin q → Fin (b+1), MvPolynomial.eval (fun i => ((u i).val : Curves.Closure p)) Q ≠ 0 →
      ∃ G : Data T X n k d r J linear D, ∀ x ∈ X,
        (∀ i, (G.s x i).val = change e u (π x) (.inl i)) ∧
        (∀ j, G.y x j = change e u (π x) (.inr j))

theorem sliceCost_nonneg (hC : 0 ≤ C) (hA : 1 ≤ A) (hD : 0 ≤ D) :
    0 ≤ sliceCost k m r J C A H D := by
  have := plane_positive k m r hC
  unfold sliceCost
  positivity

def power (n d : ℕ) (linear : Bool) (ε : ℝ) := (n : ℝ) + exponent d linear + ε

theorem higher (hs : S.Nonempty) (he : 0 ≤ ε) (hA : 1 ≤ A) (hD : 0 ≤ D)
    (hZ : 1 ≤ Z) (ht : (S.card : ℝ)^(m+1) ≤ Z * p)
    (env : Envelope S T H C)
    (hbudget : b < p → Budget p k (m+1) T (A * (T.card : ℝ)^ε))
    (π : (ι → ZMod p) → Coord n → ZMod p)
    (hgeom : b < p → Charts T X q b n k (m+1) r J linear D π) :
    (X.card : ℝ) ≤ ((b : ℝ)^Fintype.card ι +
      sliceCost k m r J C A (H^(m+1)*Z) D * H^power n (m+1) linear ε) *
      (S.card : ℝ)^power n (m+1) linear ε := by
  have hH := env.positive
  have hP : 0 ≤ power n (m+1) linear ε := by unfold power exponent; split <;> positivity
  have hN : 1 ≤ (S.card : ℝ)^power n (m+1) linear ε :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hs.card_pos) hP
  have hcost := sliceCost_nonneg (k := k) (m := m) (r := r) (J := J) (H := H^(m+1)*Z)
    env.nonneg hA hD
  by_cases h : b < p
  · obtain ⟨_,Q,hq,hd,hg⟩ := hgeom h
    obtain ⟨u,hu⟩ := select h Q hq hd
    obtain ⟨G,_⟩ := hg u hu
    have hc := slices env.nonempty (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) hZ)
      (envelope_power env ht) hA he hD (hbudget h) env.nonneg env.doubling X G
    have hu' := Real.rpow_le_rpow (by positivity) env.card hP
    rw [Real.mul_rpow (by positivity) (by positivity)] at hu'
    refine hc.trans ((mul_le_mul_of_nonneg_left hu' hcost).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have h' := card_le_univ X
    rw [Fintype.card_fun,ZMod.card] at h'
    have hx : (X.card : ℝ) ≤ (b : ℝ)^Fintype.card ι :=
      by exact_mod_cast h'.trans (Nat.pow_le_pow_left (le_of_not_gt h) _)
    exact hx.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hN))

end BeyondBox.Slicing
