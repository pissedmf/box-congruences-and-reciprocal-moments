module

public import BeyondBox.RadicalBound.Base
public import BoxMoments.Metrics.Effective
public import BoxMoments.Discrepancy.Chart
public import Mathlib.Algebra.Field.ZMod

/-!
# The two exceptional orders and the projective residue comparison
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open BoxMoments

/-- Every branch through the center pulls back to a local parameter
times a unit at the ordinary exceptional divisor. -/
def branchProduct (P : Discrepancy.Prime) {s : ℕ} (u : Fin s → P.Rˣ) : P.K :=
  P.φ (∏ i, P.t * (u i : P.R))

theorem branch_order (P : Discrepancy.Prime) {s : ℕ} (u : Fin s → P.Rˣ) :
    P.v (branchProduct P u) = ↑(s : ℤ) := by
  rw [branchProduct, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Units.coe_prod]
  exact P.monomial s _

/-- A local chart at an ordinary exceptional divisor in codimension
`d`. The upstairs boundary has `a` copies through the generic point
and the downstairs pullback has `b` branches. The relative order is
specified by the equality of valuations of the two volume forms. -/
structure Order (d a b : ℕ) where
  prime : Discrepancy.Prime
  jacobian : prime.K
  chart : Discrepancy.Chart prime (d - 1) true jacobian
  up : Fin a → prime.Rˣ
  down : Fin b → prime.Rˣ
  ord : ℤ
  read : prime.v jacobian + prime.v (branchProduct prime up) =
    ↑ord + prime.v (branchProduct prime down)

theorem Order.ord_eq {d a b : ℕ} (o : Order d a b) :
    o.ord = ((d - 1 : ℕ) : ℤ) + a - b := by
  have h := o.read
  rw [o.chart.value, branch_order, branch_order, ← WithTop.coe_add, ← WithTop.coe_add] at h
  have := WithTop.coe_injective h
  omega

/-- The first blowup adds the exceptional component and pulls back all
`s` branches. The strict diagonal is contained in no boundary component. -/
def discrepancy {s : ℕ} (a : Order s 1 s) (d : Order (s - 1) 0 0) (u v : ℝ) : ℝ :=
  (a.ord : ℝ) * u + (d.ord : ℝ) * v

theorem discrepancy_eq {s : ℕ} (hs : 3 ≤ s)
    (a : Order s 1 s) (d : Order (s - 1) 0 0) (u v : ℝ) :
    discrepancy a d u v = ((s : ℝ) - 2) * v := by
  have ha : a.ord = 0 := by rw [a.ord_eq]; omega
  have hd : d.ord = (s : ℤ) - 2 := by rw [d.ord_eq]; omega
  simp [discrepancy, ha, hd]

open BoxMoments.Metrics Real

/-- A pair of integral projective coordinates. -/
@[ext] structure Pair where
  a : ℤ
  b : ℤ

def Pair.slope (x : Pair) := (x.a : ℚ) / (x.b : ℚ)

def Pair.det (x y : Pair) : ℤ := x.a * y.b - y.a * x.b

/-- A residue of the projective line. The extra bin is infinity. -/
def Pair.residue (p : ℕ) (x : Pair) : Fin (p + 1) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    if (x.b : ZMod p) = 0 then 0 else
      Fin.succ ⟨((x.a : ZMod p) / x.b).val, ZMod.val_lt _⟩
  else 0

theorem Pair.dvd_det {p : ℕ} (hp : p.Prime) {x y : Pair}
    (he : residue p x = residue p y) : (p : ℤ) ∣ x.det y := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, det, Int.cast_sub,
    Int.cast_mul, Int.cast_mul, sub_eq_zero]
  simp only [residue, dite_eq_left hp] at he
  by_cases hx : (x.b : ZMod p) = 0
  · by_cases hy : (y.b : ZMod p) = 0
    · simp [hx, hy]
    · simp [hx, hy] at he
  by_cases hy : (y.b : ZMod p) = 0
  · simp [hx, hy] at he
  rw [ite_eq_right hx, ite_eq_right hy] at he
  have hr : (x.a : ZMod p) / x.b = (y.a : ZMod p) / y.b := by
    apply ZMod.val_injective p
    exact congrArg Fin.val (Fin.succ_injective _ he)
  exact (div_eq_div_iff hx hy).mp hr

variable {A Ω : Type*} {s : ℕ}

def differences (rep : A → Pair) (x : Ω → Fin s → A) (z : Ω)
    (ik : Fin s × Fin s) : ℤ :=
  (rep (x z ik.1)).det (rep (x z ik.2))

/-- Metric input on the exceptional divisor of the second blowup.
Off the boundary the generators are the two-by-two determinants.
Primes at most `bad` need no such comparison. -/
structure ExceptionalMetric (rep : A → Pair) (F : A → ℕ) (x : Ω → Fin s → A) where
  bad : ℕ
  norm : ℕ → Ω → ℝ
  effective : Effective norm
  frames : Frames norm (fun p z => bad < p ∧ ∀ i, ¬ p ∣ F (x z i)) (differences rep x)

/-- Simultaneous reduction gives the required exceptional height without
dropping possibly negative local terms. -/
theorem ExceptionalMetric.lower {rep : A → Pair} {F : A → ℕ} {x : Ω → Fin s → A}
    (e : ExceptionalMetric rep F x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : Ω) (p : ℕ), p.Prime → e.bad < p →
      (∀ i, ¬ p ∣ F (x z i)) →
      (∀ i k, Pair.residue p (rep (x z i)) = Pair.residue p (rep (x z k))) →
      log (p : ℝ) ≤ e.effective.height z + B := by
  obtain ⟨B, hB, h⟩ := e.effective.lower e.frames
  refine ⟨B, hB, fun z p hp hb hf he => h z p hp.pos ?_ ?_⟩
  · intro q hq
    rw [hp.primeFactors, mem_singleton] at hq
    subst q
    exact ⟨hb, hf⟩
  · exact fun ik => Pair.dvd_det hp (he ik.1 ik.2)

end BeyondBox.RadicalBound
