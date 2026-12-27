module

public import BeyondBox.TwistKummer.Morphisms

/-!
# Compatibility of specialization with the geometric group law
-/

@[expose] public section

noncomputable section

open BeyondBox.GranvilleTwists WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

namespace BeyondBox.TwistKummer


open Geometric

variable {A B : ℤ} {g : ℕ} {I : Type*} {Q : Presentation g I} {t u : ℚ}
  {v : ChartValue (cubic A B) I}

theorem ChartValue.ordinate_sq (v : ChartValue (cubic A B) I) (hu : u^2 = v.root^2)
    (i : Option I) : (kernel v.F : ℚ) * v.y u i ^ 2 = cubic A B (v.x i) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with rfl | rfl
  · exact v.y_sq i
  rw [v.y_neg, neg_sq, v.y_sq]

namespace Presentation

def lift (Q : Presentation g I) (t : ℚ) (v : ChartValue (cubic A B) I) (u : ℚ) : K :=
  root (kernel v.F) * (u:K) / (Q.scale.value t:K)

private theorem root_ne (a : ℤ) : root (kernel a) ≠ 0 := by
  intro h
  have hn : (kernel a:K) ≠ 0 := by exact_mod_cast (kernel_squarefree a).ne_zero
  exact hn (by rw [← root_sq, h]; simp)

private theorem u_ne (hu : u^2 = v.root^2) : (u:K) ≠ 0 := by
  have hh : u ≠ 0 := fun hz ↦ pow_ne_zero 2 v.root_ne (by rw [← hu, hz]; simp)
  exact_mod_cast hh

theorem lift_ne (hv : Q.At t v) (hu : u^2 = v.root^2) : Q.lift t v u ≠ 0 :=
  div_ne_zero (mul_ne_zero (root_ne _) (u_ne hu))
    (by exact_mod_cast (Domain.of_at hv).nonzero)

theorem lift_sq (h : Q.Identities A B) (hv : Q.At t v) (hu : u^2 = v.root^2) :
    Q.lift t v u ^ 2 = ((Q.binary.branch.eval t : ℚ) : K) := by
  have ht := Domain.of_at hv
  have hs : (Q.scale.value t : K) ≠ 0 := by exact_mod_cast ht.nonzero
  rw [lift, div_pow, mul_pow, root_sq, div_eq_iff (pow_ne_zero 2 hs)]
  have he := h.base ht
  rw [(Q.x none).value_eq (hv.2.2.1 none), ← v.root_sq, ← hu] at he
  exact_mod_cast he

theorem lift_ordinate (hv : Q.At t v) (hu : u^2 = v.root^2) (i : Option I) :
    Q.ordinate t (Q.lift t v u) i = root (kernel v.F) * (v.y u i:K) := by
  have hs : (Q.scale.value t : K) ≠ 0 := by exact_mod_cast (Domain.of_at hv).nonzero
  rw [ordinate, lift, mul_div_cancel₀ _ hs]
  cases i with
  | none => rfl
  | some j =>
    rw [ordinates, (Q.z j).value_eq (hv.2.2.2 j), ChartValue.y, Rat.cast_div,
      Rat.cast_mul, Rat.cast_intCast, ← root_sq]
    have hn := root_ne v.F
    have hu' := u_ne hu
    field_simp

theorem specializes (e : 4*A^3 + 27*B^2 ≠ 0) (h : Q.Identities A B)
    (hv : Q.At t v) (hu : u^2 = v.root^2) (i : Option I) :
    (evaluate e).point (kernel v.F) (v.x i) (v.y u i) =
      toPoint e h (Domain.of_at hv) (lift_sq h hv hu) (lift_ne hv hu) i := by
  change point e _ _ _ = _
  rw [point_eq e (v.ordinate_sq hu i), toPoint, Point.some.injEq, lift_ordinate hv hu,
    (Q.x i).value_eq (hv.2.2.1 i)]
  exact ⟨rfl, rfl⟩

end Presentation

end BeyondBox.TwistKummer
