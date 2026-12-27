module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import BoxMoments.Support.Primes
public import Mathlib.Data.Fintype.BigOperators

/-!
# Avoiding hypersurfaces and extracting a weighted residue class
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open scoped NNRat
open MvPolynomial

variable {n s L : ℕ}

/-- A subset of an unequal grid escaping a hypersurface. -/
theorem grid_escape {P : MvPolynomial (Fin n) ℤ} (hP : P ≠ 0)
    (D : Fin n → Finset ℤ) (E : Finset (Fin n → ℤ))
    (hE : ∀ x ∈ E, ∀ i, x i ∈ D i)
    (hL : 0 < L) (hD : ∀ i, L ≤ (D i).card)
    (hbig : (∑ i, P.degreeOf i) * ∏ i, (D i).card < L * E.card) :
    ∃ x ∈ E, eval x P ≠ 0 := by
  by_contra! hz
  let Z := (Fintype.piFinset D).filter fun x => eval x P = 0
  have hsub : E ⊆ Z := fun x hx =>
    mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (hE x hx), hz x hx⟩
  have h := schwartz_zippel_sum_degreeOf hP D
  have hlt : (0 : ℚ≥0) < L := by positivity
  have hs : ∀ i, (0 : ℚ≥0) < (D i).card := fun i => by exact_mod_cast hL.trans_le (hD i)
  have hs' : 0 < ∏ i, ((D i).card : ℚ≥0) := prod_pos fun i _ => hs i
  have ht : (E.card : ℚ≥0) / ∏ i, ((D i).card : ℚ≥0) ≤
      (∑ i, (P.degreeOf i : ℚ≥0)) / L := by
    refine le_trans ?_ (h.trans ?_)
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hs'.le
    · rw [div_eq_mul_inv, sum_mul]
      simp_rw [← div_eq_mul_inv]
      exact sum_le_sum fun i _ => div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlt
        (by exact_mod_cast hD i)
  rw [div_le_div_iff₀ hs' hlt, mul_comm (E.card : ℚ≥0)] at ht
  exact hbig.not_ge (by exact_mod_cast ht)

/-- Index tuples of affine coordinates in the order of the product grid. -/
def flatten (x : Fin s → Fin n → ℤ) (i : Fin (s*n)) : ℤ :=
  x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem flatten_injective : Function.Injective (fun x : Fin s → Fin n → ℤ => flatten x) := by
  intro x y h
  funext j i
  simpa [flatten] using congrFun h (finProdFinEquiv (j,i))

/-- A fixed nonempty principal open meets a sufficiently dense tuple grid. -/
theorem tuple_escape {P : MvPolynomial (Fin (s*n)) ℤ} (hP : P ≠ 0)
    (D : Fin n → Finset ℤ) (E : Finset (Fin n → ℤ))
    (hE : ∀ x ∈ E, ∀ i, x i ∈ D i)
    (hL : 0 < L) (hD : ∀ i, L ≤ (D i).card)
    (hbig : (∑ i, P.degreeOf i) * (∏ i, (D i).card)^s < L * E.card^s) :
    ∃ x : Fin s → Fin n → ℤ, (∀ j, x j ∈ E) ∧ eval (flatten x) P ≠ 0 := by
  let U := Fintype.piFinset fun _ : Fin s => E
  let F := U.image flatten
  let A (i : Fin (s*n)) := D (finProdFinEquiv.symm i).2
  have hinc : ∀ y ∈ F, ∀ i, y i ∈ A i := by
    intro y hy i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hE _ (Fintype.mem_piFinset.mp hx _) _
  have hcard : F.card = E.card^s := by
    rw [show F = U.image flatten from rfl, card_image_of_injective _ flatten_injective]
    simp [U]
  have hprod : (∏ i, (A i).card) = (∏ i, (D i).card)^s := by
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    simp only [A, Equiv.symm_apply_apply, prod_const, card_univ, Fintype.card_fin]
  rw [← hprod, ← hcard] at hbig
  obtain ⟨y,hy,hn⟩ := grid_escape hP A F hinc hL (fun i => hD _) hbig
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact ⟨x, Fintype.mem_piFinset.mp hx, hn⟩

end BeyondBox.WeightedDiagonal

namespace BeyondBox.WeightedDiagonal

variable {n d D T : ℕ}

/-- The two short blocks use the prime, the long block its cube. -/
def Matches (w : Fin n → ℕ) (p : ℕ) (x y : Fin n → ℤ) : Prop :=
  ∀ i, (p : ℤ)^w i ∣ y i - x i

theorem weighted_class (w : Fin n → ℕ) (hw : ∑ i, w i = d)
    (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℕ)
    (hT : 1 < T) (ha : ∀ x ∈ E, 0 < a x ∧ a x ≤ T^D) :
    ∃ p : ℕ, p.Prime ∧ T < p ∧ p ≤ 2 ^ (2 * D + 1) * T ∧
      ∃ W ⊆ E, E.card ≤ 2 * p^d * W.card ∧ (∀ x ∈ W, ¬ p ∣ a x) ∧
        ∀ x ∈ W, ∀ y ∈ W, Matches w p x y := by
  obtain ⟨p,hp,ht,hu,hm⟩ := BoxMoments.Support.good_prime E a hT ha
  let : NeZero p := ⟨hp.ne_zero⟩
  let S := E.filter fun x => ¬p ∣ a x
  let R := (i : Fin n) → ZMod (p^w i)
  let residue (x : Fin n → ℤ) : R := fun i => x i
  let W (r : R) := S.filter fun x => residue x = r
  obtain ⟨r,_,hr⟩ := exists_max_image (univ : Finset R) (fun r => (W r).card) univ_nonempty
  have hc : S.card ≤ p^d * (W r).card := by
    calc
      S.card = ∑ t : R, (W t).card := card_eq_sum_card_fiberwise (f := residue)
        fun _ _ => mem_univ _
      _ ≤ ∑ _ : R, (W r).card := sum_le_sum hr
      _ = p^d * (W r).card := by
        simp only [sum_const, card_univ, smul_eq_mul, R, Fintype.card_pi, ZMod.card,
          prod_pow_eq_pow_sum, hw]
  refine ⟨p,hp,ht,hu,W r,(filter_subset _ _).trans (filter_subset _ _),?_,?_,?_⟩
  · rw [mul_assoc]
    exact hm.trans (Nat.mul_le_mul_left _ hc)
  · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2
  · intro x hx y hy i
    have he := congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) i
    simpa only [Int.natCast_pow] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) (p^w i)).mp he

end BeyondBox.WeightedDiagonal
