module

public import BeyondBox.TwistFrames.Concrete
public import BeyondBox.TwistRootBounds.Reduction
public import BeyondBox.TwistPlanar.Main
public import BoxMoments.Pairing.Orient

/-!
# Subpower bounds for the discarded events
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

variable {A B : ℤ} {X η M : ℝ}

def coeff (A B : ℤ) : ℝ := 1 + |(A:ℝ)| + |(B:ℝ)|

structure Allowance (A B : ℤ) (η X M : ℝ) : Prop where
  x : 1 < X
  eight : 8 ≤ M
  size : coeff A B ≤ M
  eta : η⁻¹ ≤ M
  divisors : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ X^2 → (q.divisors.card:ℝ) ≤ M
  roots : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ X^2 → ((rootSet A B q).card:ℝ) ≤ M
  cost : M^6 ≤ X^(lossExp η)

theorem Allowance.one (D : Allowance A B η X M) : 1 ≤ M := by linarith [D.eight]

theorem Allowance.pos (D : Allowance A B η X M) : 0 < M := zero_lt_one.trans_le D.one

theorem Allowance.loss (D : Allowance A B η X M) :
    M ≤ X^(lossExp η) :=
  (show M ≤ M^6 by simpa using pow_le_pow_right₀ D.one (by decide : 1 ≤ 6)).trans D.cost

private theorem absorb (hx : 1 < X) {C ε : ℝ} (he : 0 < ε)
    (hc : C ≤ X^ε) {q : ℕ} (h : (q:ℝ) ≤ X^2) :
    C * (q:ℝ)^ε ≤ X^(3*ε) := by
  have hx0 := zero_lt_one.trans hx
  refine (mul_le_mul hc (Real.rpow_le_rpow (by positivity) h he.le)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul hx0.le,← Real.rpow_add hx0]
  congr 1
  push_cast
  ring

theorem eventual_allowance (hd : 4*A^3+27*B^2 ≠ 0) (hη : 0 < η) :
    ∀ᶠ X in atTop, ∃ M, Allowance A B η X M := by
  let ε := lossExp η / 18
  have he : 0 < ε := by unfold ε lossExp; positivity
  obtain ⟨C,_,hc⟩ := BoxMoments.Pairing.divisor_subpower he
  obtain ⟨R,_,hr⟩ := TwistRootBounds.concrete_root_bound hd ε he
  have h (c : ℝ) := (tendsto_rpow_atTop he).eventually (eventually_ge_atTop c)
  filter_upwards [eventually_gt_atTop (1:ℝ),h C,h R,h 8,h (coeff A B),h η⁻¹]
    with X hx hC hR h8 hAB hη'
  have hu := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : ε ≤ 3*ε)
  refine ⟨X^(3*ε),hx,h8.trans hu,hAB.trans hu,hη'.trans hu,?_,?_,?_⟩
  · exact fun q hq hq' => (hc q hq).trans (absorb hx he hC hq')
  · exact fun q hq hq' => (hr q hq).trans (absorb hx he hR hq')
  · rw [← Real.rpow_mul_natCast (zero_lt_one.trans hx).le]
    exact le_of_eq (by congr 1; unfold ε; push_cast; ring)

theorem global_crowd (A B : ℤ) (q : ℕ) (hq : 0 < q) (Y : ℝ) (hY : 0 < Y)
    (S : Finset Vec) (h : ∀ v ∈ S, VPrim v ∧ H v ≤ Y ∧ q^2 ∣ (Q A B v).natAbs) :
    (S.card:ℝ) ≤ 8 * ((rootSet A B q).card:ℝ) * (1 + Y^2/(q:ℝ)^2) :=
  TwistPlanar.crowd A B tag_spec span_cross q hq Y hY S h

end BeyondBox.TwistFrames
