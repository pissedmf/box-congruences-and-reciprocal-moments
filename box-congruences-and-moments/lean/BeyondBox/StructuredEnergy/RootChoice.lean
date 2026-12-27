module

public import BeyondBox.StructuredEnergy.Collision
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Selecting roots modulo power cosets
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {K : Type*} [Field K] {e d : ℕ} {L : K → K} {U : Finset K}

theorem polynomial_fibre [DecidableEq K] {P : K[X]} (hP : 0 < P.natDegree) (S : Finset K) (t : K) :
    (fibre S (fun y => P.eval y) t).card ≤ P.natDegree := by
  by_contra! h
  have he : P = C t := eq_of_natDegree_lt_card_of_eval_eq' P (C t)
    (fibre S (fun y => P.eval y) t)
    (fun x hx => by rw [eval_C, (mem_fibre.mp hx).2]) (by simpa using h)
  rw [he, natDegree_C] at hP
  exact lt_irrefl _ hP

theorem power_fibre [DecidableEq K] (he : 0 < e) (S : Finset K) (t : K) :
    (fibre S (fun x => x ^ e) t).card ≤ e := by
  simpa using polynomial_fibre (P := X ^ e) (by simpa using he) S t

private def orbit (e : ℕ) (x : K) : Set K := {a | ∃ b : K, b ≠ 0 ∧ x = b ^ e * a}

private theorem orbit_sub {x y u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u ^ e * x = v ^ e * y) : orbit e y ⊆ orbit e x := by
  rintro a ⟨b,hb,rfl⟩
  refine ⟨u⁻¹ * v * b, mul_ne_zero (mul_ne_zero (inv_ne_zero hu) hv) hb, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero e hu)
  have hi : u * (u⁻¹ * v * b) = v * b := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  rw [h, ← mul_assoc (u ^ e), ← mul_pow, hi, mul_pow, mul_assoc]

/-- Choose a representative shared by every element in the same power coset. -/
theorem root_choice (e : ℕ) (L : K → K) :
    ∃ c r : K → K, (∀ y, r y ≠ 0 ∧ L y = r y ^ e * c y) ∧
      ∀ y z u v, u ≠ 0 → v ≠ 0 → u ^ e * L y = v ^ e * L z → c y = c z := by
  let pick := fun S : Set K => if h : S.Nonempty then h.choose else 0
  let c := fun y => pick (orbit e (L y))
  have hc : ∀ y, ∃ b : K, b ≠ 0 ∧ L y = b ^ e * c y := by
    intro y
    have h : (orbit e (L y)).Nonempty := ⟨L y, 1, one_ne_zero, by simp⟩
    change pick (orbit e (L y)) ∈ orbit e (L y)
    unfold pick
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨c, fun y => (hc y).choose, fun y => (hc y).choose_spec, ?_⟩
  intro y z u v hu hv h
  exact congrArg pick (Set.Subset.antisymm (orbit_sub hv hu h.symm) (orbit_sub hu hv h))

/-- Bound the total multiplicity of any chosen root without counting cosets.
Multiply every row in its fibre by all nonzero powers and count the resulting
values in the nonzero field. Each value costs at most d e pairs. -/
theorem chosen_fibre [DecidableEq K] [Fintype K] {c r : K → K}
    (he : 0 < e) (hL : ∀ y ∈ U, L y ≠ 0)
    (hd : ∀ t, (fibre U L t).card ≤ d)
    (hr : ∀ y, r y ≠ 0 ∧ L y = r y ^ e * c y)
    (hc : ∀ y z u v, u ≠ 0 → v ≠ 0 → u ^ e * L y = v ^ e * L z → c y = c z) (w : K) :
    (fibre U r w).card ≤ d * e := by
  let W := fibre U r w
  let T : Finset K := univ.erase 0
  let g : K × K → K := fun x => x.2 ^ e * L x.1
  have ht : T.Nonempty := ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩
  apply le_of_mul_le_mul_right _ ht.card_pos
  rw [← card_product]
  apply card_le_mul_card_image_of_maps_to (f := g)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    exact mem_erase.mpr ⟨mul_ne_zero (pow_ne_zero _ (mem_erase.mp h₂).1)
      (hL _ (mem_fibre.mp h₁).1), mem_univ _⟩
  · intro t _
    by_cases h : ((W ×ˢ T).filter fun x => g x = t).Nonempty
    · obtain ⟨a,ha⟩ := h
      obtain ⟨haW,haT⟩ := mem_product.mp (mem_filter.mp ha).1
      have hs : ((W ×ˢ T).filter fun x => g x = t) ⊆
          fibre U L (L a.1) ×ˢ fibre T (fun v => v ^ e) (a.2 ^ e) := by
        intro x hx
        obtain ⟨hxW,hxT⟩ := mem_product.mp (mem_filter.mp hx).1
        have heq : x.2 ^ e * L x.1 = a.2 ^ e * L a.1 :=
          (mem_filter.mp hx).2.trans (mem_filter.mp ha).2.symm
        have hca := hc _ _ _ _ (mem_erase.mp hxT).1 (mem_erase.mp haT).1 heq
        have heL : L x.1 = L a.1 := by
          rw [(hr _).2, (hr a.1).2, hca, (mem_fibre.mp hxW).2, (mem_fibre.mp haW).2]
        rw [heL] at heq
        exact mem_product.mpr ⟨mem_fibre.mpr ⟨(mem_fibre.mp hxW).1,heL⟩,
          mem_fibre.mpr ⟨hxT,mul_right_cancel₀ (hL _ (mem_fibre.mp haW).1) heq⟩⟩
      apply (card_le_card hs).trans
      rw [card_product]
      exact Nat.mul_le_mul (hd _) (power_fibre he _ _)
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact Nat.zero_le _

end BeyondBox.StructuredEnergy
