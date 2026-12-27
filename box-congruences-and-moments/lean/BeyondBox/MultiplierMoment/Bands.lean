module

public import BeyondBox.MultiplierMoment.Variation
public import BeyondBox.MultiplierMoment.Assemble

/-!
# Transfer from variation to disjoint families of rectangular block sums
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs.Hyperbola
open DirichletCharacter
open scoped ComplexConjugate

variable {q f d j b M N K X : ℕ} {s t u : Finset ℕ}
    {I J L : ℕ → Finset ℤ} {T R : ℝ}

private theorem rescaled_variation (hr : 0 ≤ R) (h : Variation X R)
    (hf : 0 < f) (hfx : f ≤ X) {χ : DirichletCharacter ℂ f} (hχ : χ ≠ 1)
    (hM : M ≤ X) (hI : Family M s I) (hd : 0 < d) :
    ∑ i ∈ s, ‖S χ (slice d (I i))‖ ^ 2 ≤ R * ((M : ℝ) / d) :=
  (h f hf hfx χ hχ _ ((Nat.div_le_self M d).trans hM) _ _ (hI.rescale hd)).trans
    (mul_le_mul_of_nonneg_left Nat.cast_div_le hr)

private theorem energy_disjoint (hr : 0 ≤ R) (h : Variation X R)
    (hf : 0 < f) (hfx : f ≤ X) {χ : DirichletCharacter ℂ f} (hχ : χ ≠ 1)
    (hM : M ≤ X) (hN : N ≤ X) (hK : K ≤ X)
    (hI : Family M s I) (hJ : Family N t J) (hL : Family K u L)
    (hd : 0 < d) (hj : j ∣ d) (hb : 0 < b) :
    (∑ z ∈ s ×ˢ (t ×ˢ u), energy3 (slice (j * b) (I z.1))
      (slice (d / j) (J z.2.1)) (slice d (L z.2.2)) χ) ≤
      R ^ 3 * ((M : ℝ) * N * K) / (d : ℝ) ^ 2 := by
  have hj' := Nat.pos_of_dvd_of_pos hj hd
  have hp := Nat.mul_pos hj' hb
  have h1 := rescaled_variation hr h hf hfx hχ hM hI hp
  have h2 := rescaled_variation hr h hf hfx hχ hN hJ (quotient_pos hd hj)
  have h3 := rescaled_variation hr h hf hfx hχ hK hL hd
  have h4 := h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg M)
    (by positivity : 0 < (j : ℝ)) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right j hb))) hr)
  simp only [sum_product, energy3, norm_mul, Complex.norm_conj, mul_pow]
  have he := mul_le_mul h4 (mul_le_mul h2 h3
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
      (by positivity)
  refine le_trans ?_ (he.trans_eq ?_)
  · simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, le_refl]
  rw [Nat.cast_div_charZero hj]
  field_simp

theorem disjoint_second [NeZero q] (ht : Cost X T) (hq : q ≤ X)
    (hr : 0 ≤ R) (h : Variation X R)
    (hM : M ≤ X) (hN : N ≤ X) (hK : K ≤ X)
    (hI : Family M s I) (hJ : Family N t J) (hL : Family K u L) :
    (∑ z ∈ s ×ˢ (t ×ˢ u), ∑ a ∈ units q,
      ((F q a (I z.1) (J z.2.1) (L z.2.2) : ℝ) -
        mean q (I z.1) (J z.2.1) (L z.2.2)) ^ 2) ≤
      (q.totient : ℝ) * (T ^ 7 * R ^ 3) * D q M N K := by
  have ht' := ht.pos
  have hd0 : 0 ≤ D q M N K := by unfold D; positivity
  let A := T * R ^ 3 * D q M N K
  refine (from_levels (ht.mono hq) (s := s ×ˢ (t ×ˢ u)) (fun z => I z.1)
    (fun z => J z.2.1) (fun z => L z.2.2) (by unfold A; positivity : 0 ≤ A) ?_).trans_eq
    (by unfold A; ring)
  intro d hd j hj b hb
  have hp := Nat.pos_of_mem_divisors hd
  have hm := Nat.dvd_of_mem_divisors hd
  have hf := quotient_pos (NeZero.pos q) hm
  have : NeZero (q / d) := ⟨hf.ne'⟩
  have hfx := (Nat.div_le_self q d).trans hq
  unfold moment
  rw [sum_comm]
  refine (sum_le_sum fun χ hχ => energy_disjoint hr h hf hfx (mem_filter.mp hχ).2
    hM hN hK hI hJ hL hp (Nat.dvd_of_mem_divisors hj) (Nat.pos_of_mem_divisors hb)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc : Fintype.card (DirichletCharacter ℂ (q / d)) = (q / d).totient := by
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
  have hu := card_filter_le (univ : Finset (DirichletCharacter ℂ (q / d))) (fun χ => χ ≠ 1)
  rw [card_univ, hc] at hu
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity)).trans ?_
  have hl := totient_lower (ht.tau _ hfx) hf
  have hh : (q : ℝ) ≤ (T * (q / d).totient) * (d : ℝ) ^ 2 := by
    have he : (q : ℝ) = ((q / d : ℕ) : ℝ) * d := by exact_mod_cast (Nat.div_mul_cancel hm).symm
    rw [he]
    exact mul_le_mul hl (le_self_pow₀ (show (1 : ℝ) ≤ d by exact_mod_cast hp)
      (by decide)) (by positivity) (by positivity)
  have hv : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have ha := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ ((q / d).totient : ℝ) * R ^ 3 * ((M : ℝ) * N * K))
  unfold A D
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) hv]
  linarith

end BeyondBox.MultiplierMoment
