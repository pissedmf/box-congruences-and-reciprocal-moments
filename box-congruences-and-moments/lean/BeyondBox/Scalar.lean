module

public import BeyondBox.ResidueColours
public import BoxMoments.Counting.Reduced
public import BoxMoments.Moments.Repeated

/-!
# The multilinear case of the sparse comparison

An integer list represents its image modulo p. The bound below is local to the
specified lists, so we can restrict a fibre without assuming the pieces have
small doubling. A comparison counts solutions with no short polynomial motion
over the algebraic closure. Here it is a hypothesis, not a consequence of (V).
-/

@[expose] public section

noncomputable section

open Finset BoxMoments

namespace BeyondBox

variable {p k K : ℕ} [Fact p.Prime] {A : Finset ℤ} {B : ℝ}

/-- Scalar specialization of Input 3.1, after optimizing the lengths.
B includes the volume loss and the implied constant. -/
def MultiBound (p : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℤ) (K : ℕ) (B : ℝ) : Prop :=
  ∀ (F : Path.Systems ι p) (E : Finset (ι → ℤ)), E ⊆ box S →
    (∀ x ∈ E, Path.Good (Grid.rect (fun _ => 1)) F K x) →
    (E.card : ℝ) ≤ B * max 1 ((box S).card / (p : ℝ))

theorem reciprocal_fibre (hk : k < p) (hu : ∀ x ∈ A, IsUnit (x : ZMod p))
    (h : MultiBound p (fun _ : Fin k => A) K B)
    (c : ZMod p) (hc : IsUnit c) (b : Fin k → Fin k) (t : ZMod p) :
    ((fibre (box fun _ : Fin k => fibre A (fun x => strips k (reciprocal c x)) b)
      (total (fun _ => reciprocal c)) t).card : ℝ) ≤ B * Repeated.cost p A.card k := by
  let D : RationalData p (fun _ : Fin k => 1) := RationalData.inverseData p
  let F : Path.Systems (Fin k) p := fun _ => [D.cleared (fun _ => c) t]
  have he : Repeated.cost p A.card k =
      max 1 ((box (fun _ : Fin k => A)).card / (p : ℝ)) := by
    simp [Repeated.cost, card_box]
  rw [he]
  apply h F
  · intro x hx
    exact mem_box.mpr fun i =>
      (mem_filter.mp (mem_box.mp (mem_filter.mp hx).1 i)).1
  · intro x hx
    obtain ⟨hx, ht⟩ := mem_filter.mp hx
    have ha (i) := mem_filter.mp (mem_box.mp hx i)
    apply D.good_reduced (fun _ => c) t
    · intro i
      simpa [D, RationalData.inverseData] using hu (x i) (ha i).1
    · unfold D
      rwa [RationalData.inverse_phase]
    · unfold D
      rw [RationalData.inverse_phase]
      intro J hJ
      exact sum_ne_zero_of_strips hk J hJ (by simpa using J.card_le_univ)
        (fun i => reciprocal c (x i))
        (fun i _ => (hc.mul (unit_inverse (hu _ (ha i).1))).ne_zero)
        (fun i _ => (ha i).2)

/-- The loss from recombining the colour classes is independent of p. -/
def colourCost (k : ℕ) : ℝ := ((k : ℝ) ^ k) ^ (2*k - 1)

theorem large_prime_moment (hk : 0 < k) (hp : k < p) (hu : ∀ x ∈ A, IsUnit (x : ZMod p))
    (h : MultiBound p (fun _ : Fin k => A) K B) (hB : 0 ≤ B)
    (c : ZMod p) (hc : IsUnit c) (w : ℤ → ℂ) :
    evenMoment k (wave A (reciprocal c) w) ≤
      colourCost k * B * Repeated.cost p A.card k * mass A w ^ k := by
  let l x := strips k (reciprocal c x)
  have hf (b) (_ : b ∈ A.image l) :
      evenMoment k (wave (fibre A l b) (reciprocal c) w) ≤
        B * Repeated.cost p A.card k * mass (fibre A l b) w ^ k := by
    rw [← repeated_mixed, ← repeated_mass]
    exact mixed_of_fibres _ _ _ (reciprocal_fibre hp hu h c hc b)
  have hc' : (A.image l).card ≤ k ^ k := by
    simpa [Fintype.card_fun] using card_le_univ (A.image l)
  have hcost := (Repeated.cost_pos p A.card k).le
  refine (evenMoment_combine hk A l _ w (mul_nonneg hB hcost) hf).trans ?_
  rw [mul_assoc (colourCost k) B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hc') _)
    (mul_nonneg hB hcost)) (pow_nonneg (mass_nonneg _ _) _)

/-- The trivial bound at the finitely many excluded primes costs at most
the same constant as the partition argument. -/
theorem reciprocal_moment (hk : 0 < k) (hu : ∀ x ∈ A, IsUnit (x : ZMod p))
    (hi : Set.InjOn (fun x : ℤ => (x : ZMod p)) A)
    (h : k < p → MultiBound p (fun _ : Fin k => A) K B) (hB : 1 ≤ B)
    (c : ZMod p) (hc : IsUnit c) (w : ℤ → ℂ) :
    evenMoment k (wave A (reciprocal c) w) ≤
      colourCost k * B * Repeated.cost p A.card k * mass A w ^ k := by
  rcases lt_or_ge k p with hp | hp
  · exact large_prime_moment hk hp hu (h hp) (zero_le_one.trans hB) c hc w
  have ha : A.card ≤ p := by
    simpa [ZMod.card] using card_le_card_of_injOn (fun x : ℤ => (x : ZMod p))
      (t := univ) (fun _ _ => mem_univ _) hi
  have hn : (k : ℝ)^k ≤ colourCost k := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simpa [colourCost] using (pow_le_pow_right₀ (one_le_pow₀ (n := k) hk')
      (show 1 ≤ 2*k - 1 by omega))
  rw [← repeated_mixed, ← repeated_mass]
  apply mixed_of_fibres
  intro t
  have hx : ((box fun _ : Fin k => A).card : ℝ) ≤ (k : ℝ)^k := by
    simp only [card_box, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha.trans hp) _
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans (hx.trans (hn.trans ?_))
  have hpos : 0 ≤ colourCost k := by unfold colourCost; positivity
  exact (le_mul_of_one_le_right hpos hB).trans
    (le_mul_of_one_le_right (mul_nonneg hpos (zero_le_one.trans hB)) (le_max_left _ _))

end BeyondBox
