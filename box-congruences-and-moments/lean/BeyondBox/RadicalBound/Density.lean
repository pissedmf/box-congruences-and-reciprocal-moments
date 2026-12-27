module

public import BeyondBox.RadicalBound.Primes
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# From the finite interpolation grid to a uniform radical bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

section

open Real

variable {A : Type*}

/-- An affine coordinate with bounded multiplicities. For primitive vectors
both signs can be kept. Infinity may be sent to zero and excluded by one
factor in the open-set polynomial. -/
structure Chart (A : Type*) where
  coordinate : A → ℚ
  mult : ℕ
  fibers : ∀ (S : Finset A) (q : ℚ), (∀ x ∈ S, coordinate x = q) → S.card ≤ mult

/-- A nonempty principal open meets the Cartesian power of any sufficiently
large set of arguments, by interpolation in each coordinate. -/
theorem Chart.grid {s : ℕ} (c : Chart A) (P : MvPolynomial (Fin s) ℚ) (hp : P ≠ 0)
    (S : Finset A) (hS : c.mult * P.totalDegree < S.card) :
    ∃ x : Fin s → A, (∀ i, x i ∈ S) ∧ MvPolynomial.eval (c.coordinate ∘ x) P ≠ 0 := by
  have hc := card_le_mul_card_image (f := c.coordinate) S c.mult (fun q _ =>
    c.fibers _ q (fun _ hx => (mem_filter.mp hx).2))
  have hd : P.totalDegree < (S.image c.coordinate).card := by
    by_contra! h
    exact hS.not_ge (hc.trans (Nat.mul_le_mul_left _ h))
  by_contra! hz
  refine hp (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
    (fun _ => S.image c.coordinate)
    (fun i => (P.degreeOf_le_totalDegree i).trans_lt hd) ?_)
  intro y hy
  choose x hx he using fun i => mem_image.mp (hy i)
  have hxy : c.coordinate ∘ x = y := funext he
  rw [← hxy]
  exact hz x hx

/-- Uniform control of a union of residue classes, when every class
misses the same principal open in its Cartesian power. -/
theorem Chart.residue_bound {s p : ℕ} (c : Chart A)
    (P : MvPolynomial (Fin s) ℚ) (hp : P ≠ 0)
    (r : A → Fin (p + 1)) (S : Finset A)
    (h : ∀ x : Fin s → A, (∀ i, x i ∈ S) → MvPolynomial.eval (c.coordinate ∘ x) P ≠ 0 →
      (∀ i k, r (x i) = r (x k)) → False) :
    S.card ≤ c.mult * P.totalDegree * (p + 1) := by
  refine (card_le_mul_card_image (f := r) S (c.mult * P.totalDegree) ?_).trans
    (Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image r)))
  intro b _
  by_contra! hb
  obtain ⟨x, hx, he⟩ := c.grid P hp _ hb
  exact h x (fun i => (mem_filter.mp (hx i)).1) he fun i k =>
    (mem_filter.mp (hx i)).2.trans (mem_filter.mp (hx k)).2.symm

/-- The comparison on a fixed grid open for good primes. The scale
and the score cutoff will be chosen only after these data. -/
structure Comparison (height : A → ℝ) (F : A → ℕ) (n j s : ℕ) (γ : ℝ) where
  chart : Chart A
  polynomial : MvPolynomial (Fin s) ℚ
  nonzero : polynomial ≠ 0
  residue : ∀ p : ℕ, A → Fin (p + 1)
  bad : ℕ
  cost : ℝ
  compare : ∀ (x : Fin s → A), MvPolynomial.eval (chart.coordinate ∘ x) polynomial ≠ 0 →
    ∀ p : ℕ, p.Prime → bad < p → (∀ i, ¬ p ∣ F (x i)) →
      (∀ i k, residue p (x i) = residue p (x k)) →
      ((s : ℝ) - 2) * log (p : ℝ) ≤
        (∑ i, score height F n j (x i)) + γ * (∑ i, log (height (x i))) + cost

end

open Real

variable {A : Type*} {height : A → ℝ} {F : A → ℕ} {n j s : ℕ} {ε γ : ℝ}

/-- Two copies of the trivial score bound pay for the two units of
discrepancy lost on the diagonal. The other copies use the cutoff. -/
theorem Growth.score_sum (g : Growth height F n) (hs : 2 ≤ (s : ℝ))
    {h b : ℝ} (x : Fin s → A) (hx : ∀ i, log (height (x i)) ≤ h ∧
      score height F n j (x i) ≤ b) :
    (∑ i, score height F n j (x i)) ≤ ((s : ℝ) - 2) * b + 2 * (j * h + g.cost) := by
  let a := min b (j * h + g.cost)
  have hsum : (∑ i, score height F n j (x i)) ≤ ∑ _i : Fin s, a := by
    apply sum_le_sum
    intro i _
    exact le_min (hx i).2 ((g.score_le (j := j) _).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hx i).1 (by positivity)) _))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hab : a ≤ b := min_le_left _ _
  have hj : a ≤ j * h + g.cost := min_le_right _ _
  linarith only [hsum, hj, mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hs)]

theorem Comparison.density_at (g : Growth height F n)
    (c : Comparison height F n j s γ) (hs : 3 ≤ s) (he : 0 < ε) (hγ : 0 ≤ γ)
    (hgain : 2 * (j : ℝ) + γ * s ≤ ((s : ℝ) - 2) * ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h b : ℝ, 0 ≤ h → 0 ≤ b →
      ∀ S : Finset A, (∀ x ∈ S, log (height x) ≤ h ∧ score height F n j x ≤ b) →
        (S.card : ℝ) ≤ C * exp (b + ε * h) := by
  let K := max (max (g.cost + 1) (c.bad : ℝ)) (2 * g.cost + c.cost)
  have hK : g.cost < K :=
    (lt_add_one g.cost).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hK₀ : (c.bad : ℝ) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK₁ : 2 * g.cost + c.cost ≤ K := le_max_right _ _
  have hK₂ := g.nonneg.trans hK.le
  have hs' : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  obtain ⟨C, hc, hcover⟩ :=
    g.cover he hK (c.chart.mult * c.polynomial.totalDegree)
  refine ⟨C, hc, fun h b hh hb S hS => hcover h b hh hb S (fun x hx => (hS x hx).1) ?_⟩
  intro p hp hlo
  have hbad : c.bad < p := by
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hb' : (c.bad : ℝ) < p := by
      linarith only [hK₀, hb, mul_nonneg he.le hh, hlo, log_le_sub_one_of_pos hp']
    exact_mod_cast hb'
  apply c.chart.residue_bound c.polynomial c.nonzero (c.residue p)
  intro x hx hx' heq
  have hcomp := c.compare x hx' p hp hbad (fun i => (mem_filter.mp (hx i)).2) heq
  have ht := fun i => hS (x i) (mem_filter.mp (hx i)).1
  have hsum := g.score_sum (by linarith only [hs']) x ht
  have hu : (∑ i, log (height (x i))) ≤ ∑ _i : Fin s, h :=
    sum_le_sum fun i _ => (ht i).1
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  have hr := mul_lt_mul_of_pos_left hlo (by linarith only [hs'] : 0 < (s : ℝ) - 2)
  linarith only [hr, hcomp, hsum, hK₁, mul_le_mul_of_nonneg_right hs' hK₂,
    mul_le_mul_of_nonneg_left hu hγ, mul_le_mul_of_nonneg_right hgain hh]

/-- A comparison on a fixed open for arbitrarily large products implies
the simultaneous height and score estimate. -/
theorem density_of_comparisons (g : Growth height F n)
    (hc : ∀ s : ℕ, 3 ≤ s → ∀ γ : ℝ, 0 < γ →
      Nonempty (Comparison height F n j s γ)) :
    Density height F n j := by
  intro ε he
  obtain ⟨s, hs⟩ := exists_nat_gt (max 3 ((2 * (j : ℝ) + 2 * ε) / (ε / 2)))
  have hs' : 3 ≤ s := by exact_mod_cast ((le_max_left _ _).trans hs.le)
  have hgain := (div_lt_iff₀ (half_pos he)).mp ((le_max_right _ _).trans_lt hs)
  obtain ⟨c⟩ := hc s hs' _ (half_pos he)
  exact c.density_at g hs' he (half_pos he).le (by linarith only [hgain])

end BeyondBox.RadicalBound
