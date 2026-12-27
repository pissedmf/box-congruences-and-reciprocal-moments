module

public import BeyondBox.FibreFamily.Flip

/-!
# The second block may be exchanged with the first before taking limits
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

theorem Root.infinite (R : Root D A r m) : Infinite K := by
  have h : 0 < R.step := by
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr R.positive
    have h : 0 < (R.den:ℝ)*R.step := by rw [R.slope]; positivity
    exact pos_of_mul_pos_right h (Nat.cast_nonneg R.den)
  apply Infinite.of_injective (fun i : ℕ => r^i)
  intro i j hij
  have ha := R.value.pow i
  have hb := R.value.pow j
  change r^i = r^j at hij
  rw [hij] at ha
  have he := mul_right_cancel₀ h.ne' (le_antisymm (hb.bound ha.high) (ha.bound hb.high))
  exact_mod_cast he

namespace Raw

variable (T : Raw R γ d b)

def swap : Raw R (γ ∘ flip) d b where
  l := T.l
  freeze := T.freeze
  equation := MvPolynomial.rename flip T.equation
  total := (MvPolynomial.totalDegree_rename_le _ _).trans T.total
  fixed_equation e := by rw [coeff_flip]; exact T.fixed_equation _
  pole e := by
    rw [coeff_flip,← exchange_weight e]
    exact T.pole _
  upper e := by rw [coeff_flip]; exact T.upper _
  base j := T.base (flip j)
  fixed_base j := T.fixed_base (flip j)
  degree j := T.degree (flip j)
  motion j := T.motion (flip j)
  starts j := T.starts (flip j)
  raw j := T.raw (flip j)
  recover j := T.recover (flip j)
  witness := by
    obtain ⟨j,hj⟩ := T.witness
    refine ⟨flip j,?_⟩
    rw [MvPolynomial.pderiv_rename flip.injective,eval_flip]
    exact hj
  order := by
    rw [eval_flip (fixed r).subtype (fun j => T.base j + X^b * T.raw j) T.equation]
    exact T.order

def over_swap (H : T.OverBase) : T.swap.OverBase where
  k := H.k
  field := H.field
  embed := H.embed
  constant := H.constant
  base j := H.base (flip j)
  equation e := by
    let := H.field
    change ((MvPolynomial.rename flip T.equation).coeff e : K[X]) ∈ lifts H.embed
    rw [coeff_flip]
    exact H.equation _

theorem input_swap : T.swap.input = T.input ∘ turn := by
  funext i
  cases i with
  | inl j => rfl
  | inr e =>
    change ((MvPolynomial.rename flip T.equation).coeff e : K[X]) * (X^b)^(e 0+e 1) =
      (T.equation.coeff (exchange e) : K[X]) * (X^b)^(exchange e 0 + exchange e 1)
    rw [coeff_flip,exchange_weight]

theorem passes_swap (P : Test) : T.swap.passes P ↔ T.passes P.turned := by
  let := R.infinite
  rw [passes,passes,cleared,cleared,T.input_swap,numerator_turn,allowance,allowance,Test.degree]

end Raw

end BeyondBox.FibreFamily
