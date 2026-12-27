module

public import BeyondBox.DivisorPoisson.ProcessMarks
public import BeyondBox.DivisorPoisson.PoissonLaw

/-!
# Moment and grid estimates for a fixed set of retained Poisson marks
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open MeasureTheory Filter Real DivisorProfile RandomOscillation

namespace Rates

variable {r k : ℕ} {b : ℝ} (p : DivisorPoisson.Rates r b 0)

theorem retained_G {T : ℝ}
    (h : ∀ j ∈ p.active (p.depth k), ∀ u : ℝ, p.cutoff j < |u| →
      ‖∫ s, phase (-u * p.weight T j s) ∂p.locations‖ ≤ p.tolerance)
    (s : Finset (Fin (p.depth k))) (ξ : Fin p.m → ℝ) (hξ : ∀ i, ξ i ∈ bandSet k) :
    G (p.sampling _) (p.retained s T) ξ ≤
      ∏ j ∈ p.active (p.depth k) \ s, p.decay (p.codim (p.profile ξ j)) ^ p.d := by
  let U := p.active (p.depth k) \ s
  let F (j : Fin (p.depth k)) (y : ℝ) := ∏ i, letter r (p.weight T j y) (ξ i)
  let W (j : Fin (p.depth k)) (y : Fin p.d → ℝ) : ℂ :=
    if j ∈ U then ∏ i, F j (y i) else 1
  let ν : Measure (Fin p.d → ℝ) := Measure.pi fun _ => p.locations
  have hi (j : Fin (p.depth k)) :
      ‖∫ y, W j y ∂ν‖ ≤
        if j ∈ U then p.decay (p.codim (p.profile ξ j)) ^ p.d else 1 := by
    split
    · rename_i hj
      simp only [W, ite_eq_left hj, ν, integral_fintype_prod_eq_pow (F j),
        Fintype.card_fin, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (p.location_slot (h j (mem_sdiff.mp hj).1) ξ hξ) _
    · rename_i hj
      simp [W,hj,ν]
  have he (y : p.marks (p.depth k)) :
      (∏ i, p.retained s T y (ξ i)) = ∏ j, W j (y j) := by
    unfold retained W
    rw [Finset.prod_comm, ← prod_filter, filter_mem_eq_inter, univ_inter]
    exact prod_congr rfl fun _ _ => Finset.prod_comm
  unfold G
  simp_rw [he]
  rw [sampling, integral_fintype_prod_eq_prod W, norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hi j)).trans ?_
  rw [← prod_filter, filter_mem_eq_inter, univ_inter]

theorem eventually_retained {T : ℝ} (hT : 0 < T) :
    ∀ᶠ k : ℕ in atTop, ∀ s : Finset (Fin (p.depth k)),
      s.card * (p.m+24) ≤ p.depth k →
      (p.sampling _).real (gridBad p.m k (p.retained s T)) ≤ 3 * (((2:ℝ)^k)^2)⁻¹ := by
  filter_upwards [p.eventually_covered, p.depth_atTop.eventually (p.location_decay hT)]
    with k hk hl
  intro s hs
  refine grid_error p.hm (fun y => (p.shift_retained s T y).choose_spec.bounded)
    (p.measurable_retained s T) ?_
  intro x
  exact (moment_of_shift _ p.even (p.shift_retained s T) (p.measurable_retained s T) k x).trans
    (hk (fun ξ => G_nonneg _ _ ξ) s hs (p.retained_G hl s))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → ℕ → ℕ} {Y : Ω → ℕ → ℕ → ℝ}

def event (T : ℝ) (k : ℕ) (N : Ω → ℕ → ℕ) (Y : Ω → ℕ → ℕ → ℝ)
    (s : Finset (Fin (p.depth k))) : Set Ω :=
  {ω | p.deficient (p.depth k) (N ω) = s} ∩
    (fun ω (j : Fin (p.depth k)) (i : Fin p.d) => Y ω j i) ⁻¹' gridBad p.m k (p.retained s T)

def exceptional (T : ℝ) (k : ℕ) (N : Ω → ℕ → ℕ) (Y : Ω → ℕ → ℕ → ℝ) : Set Ω :=
  ⋃ s ∈ (p.active (p.depth k)).powerset, p.event T k N Y s

theorem eventually_process {T : ℝ} (hT : 0 < T) (hl : ProcessLaw μ p.B N Y) :
    ∀ᶠ k : ℕ in atTop, μ.real (p.exceptional T k N Y) ≤
      3 * ((2:ℝ)^k)⁻¹ + exp (-(p.depth k:ℝ)) := by
  filter_upwards [p.eventually_retained hT] with k hk
  apply p.union_patterns
  intro s _
  rcases le_total (p.depth k) (s.card * (p.m+24)) with h|h
  · exact (measureReal_mono (μ := μ) Set.inter_subset_left (measure_ne_top _ _)).trans
      ((p.rare_counts hl s h).trans (le_add_of_nonneg_left (by positivity)))
  · exact (measureReal_mono (μ := μ) Set.inter_subset_right (measure_ne_top _ _)).trans
      ((real_preimage_le (hl.marks _ _) _).trans
        ((hk s h).trans (le_add_of_nonneg_right (exp_pos _).le)))

end Rates

end BeyondBox.DivisorPoisson
