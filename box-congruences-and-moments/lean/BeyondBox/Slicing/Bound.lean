module

public import BeyondBox.Slicing.Regular

/-!
# The slicing bound with its boundary-dependent exponent
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Slicing

open scoped Pointwise

variable {p k m n r : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} {B C H : ℝ}
  {E : Finset (Fin 2 → ZMod p)} {linear : Bool}

variable {α : Type*} {D ε A : ℝ} {J : ℕ}

theorem plane_positive (k m r : ℕ) (hC : 0 ≤ C) : 1 ≤ planeCost k m r C := by
  have : 0 ≤ Curves.cost m k 2 C := by unfold Curves.cost Curves.root; positivity
  unfold planeCost
  linarith

def sliceCost (k m r J : ℕ) (C A H D : ℝ) :=
  (planeCost k m r C * (A * H^2) + J * ((m+1 : ℕ) : ℝ)) * D

/-- Projection data left by Bertini, normalization and bounded-degree
elimination. The count over the special planes is not a hypothesis. -/
structure Data (S : Finset (ZMod p)) (E : Finset α) (n k d r J : ℕ)
    (linear : Bool) (D : ℝ) where
  s : α → Fin n → S
  y : α → Fin 2 → ZMod p
  values : ∀ x ∈ E, ∀ i, y x i ∈ S
  finite : Multiplicity E s y D
  R : (Fin n → S) → ZMod p → Polynomial (ZMod p)
  test : MvPolynomial (Fin n) (ZMod p)
  nonzero : test ≠ 0
  complexity : test.totalDegree ≤ J
  vertical : ∀ t v, v ∈ S → R t v ≠ 0 ∧ (R t v).natDegree ≤ d
  equation : ∀ x ∈ E, (R (s x) (y x 1)).eval (y x 0) = 0
  regular : ∀ t, MvPolynomial.eval (Subtype.val ∘ t) test ≠ 0 →
    Ordinary p k d r linear (plane E s y t)

theorem slices (hs : S.Nonempty) (hh : 1 ≤ H) (ht : (S.card : ℝ)^(m+1) ≤ H * p)
    (hA : 1 ≤ A) (he : 0 ≤ ε) (hD : 0 ≤ D)
    (hbudget : Budget p k (m+1) S (A * (S.card : ℝ)^ε))
    (hC : 0 ≤ C) (hd : ((S+S).card : ℝ) ≤ C * S.card)
    (E : Finset α) (G : Data S E n k (m+1) r J linear D) :
    (E.card : ℝ) ≤ sliceCost k m r J C A H D *
      (S.card : ℝ)^((n : ℝ) + exponent (m+1) linear + ε) := by
  have hN : 1 ≤ (S.card : ℝ) := Nat.one_le_cast.mpr hs.card_pos
  have hB := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hN he)
  have hc := plane_positive k m r hC
  have hg (t) (h : MvPolynomial.eval (Subtype.val ∘ t) G.test ≠ 0) :=
    ordinary hs hh ht hB hbudget hC hd (E := plane E G.s G.y t)
      (by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_box.mpr (G.values _ (mem_filter.mp hx).1))
      (G.regular _ h)
  have hb := from_planes G.test G.nonzero (by positivity) hD G.finite
    (fun x hx => G.values x hx 1) _ G.vertical G.equation hg
  have hp := zero_lt_one.trans_le hN
  have hu : 1 ≤ (S.card : ℝ)^exponent (m+1) linear :=
    Real.one_le_rpow hN (by unfold exponent; split <;> positivity)
  have hv := one_le_mul_of_one_le_of_one_le hu (Real.one_le_rpow hN he)
  have hj : (G.test.totalDegree : ℝ) * ((m+1 : ℕ) : ℝ) ≤
      J * ((m+1 : ℕ) : ℝ) * ((S.card : ℝ)^exponent (m+1) linear * (S.card : ℝ)^ε) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr G.complexity) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hv)
  refine hb.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj) (by positivity)) hD).trans_eq ?_)
  rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_natCast]
  unfold sliceCost
  ring

end BeyondBox.Slicing
