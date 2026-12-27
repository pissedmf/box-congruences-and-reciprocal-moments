module

public import BeyondBox.DivisorPoisson.Twists
public import BeyondBox.DivisorPoisson.PoissonLaw

/-!
# One-sided transfer from the Poisson bound to integer divisors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Real DivisorProfile MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℕ} {r k J : ℕ} {b C c D X : ℝ}

theorem grid_to_divisors {P : Blocks J} {n m : ℕ}
    (hm : 0 < m) (hr : (r:ℝ) ≤ 2^k) (hX : 1 < X) (hn : n ≠ 0) (hnX : (n:ℝ) ≤ X)
    (hP : ∀ j q, q ∈ P j → Nat.Prime q)
    (hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin J))) P)
    (hpow : ∀ q ∈ allPrimes P, ¬ q^2 ∣ n)
    (hgrid : hit P n ∉ gridBad m k (modelFT P r X)) :
    bandNorm k (divFT r X n) ≤ gridBound m k := by
  refine (divFT_contract (allPrimes P) r k X hn hpow).trans
    (grid_sup hm (shift_picked _ r hX hn hnX) (by linarith) ?_)
  intro i hi
  rw [← hit_model_eq P r X hn hP hd]
  exact le_of_not_gt fun ht => hgrid (Set.mem_iUnion₂.mpr ⟨i,hi,ht⟩)

theorem integer_error (F : Ford D) (hm : Measurable Y)
    (hY : ∀ᵐ ω ∂μ, Y ω ∈ Icc 1 ⌊X⌋₊)
    (h : ∀ n ∈ Icc 1 ⌊X⌋₊, μ.real {ω | Y ω = n} = (↑⌊X⌋₊:ℝ)⁻¹)
    {P : Blocks J} {m : ℕ} (hm' : 0 < m) (hr : (r:ℝ) ≤ 2^k)
    (hX : 1 < X) {U : ℝ} (hl : log 2 ≤ U) (hu : U ≤ log X)
    (hP : ∀ j q, q ∈ P j → Nat.Prime q ∧ log q ≤ U)
    (hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin J))) P) :
    μ.real {ω | gridBound m k < bandNorm k (divFT r X (Y ω))} ≤
      squareCost (allPrimes P) + ((independent P).real (gridBad m k (modelFT P r X)) +
        D * (squareCost (allPrimes P) + U / log X)) := by
  let bad := gridBad m k (modelFT P r X)
  have hp (q : ℕ) (hq : q ∈ allPrimes P) : q.Prime := by
    obtain ⟨j,-,hj⟩ := mem_biUnion.mp hq
    exact (hP j q hj).1
  have hin : {ω | gridBound m k < bandNorm k (divFT r X (Y ω))} ≤ᵐ[μ]
      (⋃ q ∈ allPrimes P, {ω | q^2 ∣ Y ω}) ∪ {ω | hit P (Y ω) ∈ bad} := by
    filter_upwards [hY] with ω hω hh
    obtain ⟨hn,hn'⟩ := mem_Icc.mp hω
    have hnX : (Y ω:ℝ) ≤ X :=
      (Nat.cast_le.mpr hn').trans (Nat.floor_le (by linarith))
    by_contra hbad
    apply not_lt_of_ge (grid_to_divisors hm' hr hX (Nat.ne_of_gt hn) hnX
      (fun j q hj => (hP j q hj).1) hd ?_ ?_) hh
    · exact fun q hq hdiv => hbad (Or.inl (Set.mem_iUnion₂.mpr ⟨q,hq,hdiv⟩))
    · exact fun he => hbad (Or.inr he)
  refine (measureReal_mono_ae hin).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add (repeated_prime_cost hm hY h _ hp)
    ((uniform_count hY h (fun n => hit P n ∈ bad)).trans (F.estimate X U hl hu hX P hP hd bad))

namespace Rates

variable (p : Rates r b C)

def error (D : ℝ) (k : ℕ) :=
  exp (-(p.depth k:ℝ)) + (3 * ((2:ℝ)^k)⁻¹ + exp (-(p.depth k:ℝ)) +
    D * (exp (-(p.depth k:ℝ)) + exp (-p.loss * p.depth k)))

theorem eventually_integer (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ford D) (H : Harper C c) :
    ∀ᶠ k : ℕ in atTop, ∀ X : ℝ, 1 < X → 1 ≤ log X → (2:ℝ)^k ≤ (log X)^b →
      ∀ Y : Ω → ℕ, Measurable Y → (∀ᵐ ω ∂μ, Y ω ∈ Icc 1 ⌊X⌋₊) →
      (∀ n ∈ Icc 1 ⌊X⌋₊, μ.real {ω | Y ω = n} = (↑⌊X⌋₊:ℝ)⁻¹) →
      μ.real {ω | gridBound p.m k < bandNorm k (divFT r X (Y ω))} ≤ p.error D k := by
  filter_upwards [p.eventually_model,
    p.depth_atTop.eventually (p.eventual_regime H.rate),
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (r:ℝ))] with k hmodel hg hr
  intro X hX hX' hk Y hm hY h
  have hmin := p.edge_minimum hX hk
  have hl := hg.prime.trans hmin
  have hlo : log 2 ≤ p.cap X (p.depth k) := le_trans
    (log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 100)) (hl.trans (p.edge_cap hX _))
  have hc := integer_error F hm hY h p.hm hr hX hlo (p.cap_le hX _)
    (p.block_prime hX) (p.block_disjoint hX (p.depth k))
  have hsq := hg.squares H hX hmin
  have hpo := hmodel (hg.twists H hX' hX hk) (fun j hj => by
    linarith [(abs_le.mp (p.block_harmonic H hX hl hj)).1])
  have hu : p.cap X (p.depth k) / log X = exp (-p.loss * p.depth k) :=
    mul_div_cancel_left₀ _ (log_pos hX).ne'
  rw [hu] at hc
  exact hc.trans (add_le_add hsq (add_le_add hpo
    (mul_le_mul_of_nonneg_left (add_le_add hsq le_rfl) F.bound)))

end Rates

end BeyondBox.DivisorPoisson
