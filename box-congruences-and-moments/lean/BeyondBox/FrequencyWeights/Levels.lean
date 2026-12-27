module

public import BeyondBox.FrequencyWeights.LevelMoment
public import BeyondBox.DyadicMax.Lists
public import BeyondBox.SelbergArc.UniformScale

/-!
# From per-level Fourier moments to the dyadic variance estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FrequencyWeights

open Filter Pairs.Size Pairs.Variance
open scoped Topology

variable {ι : Type*} [DecidableEq ι] {s : ℕ → Finset ι} {ξ : ι → ℝ} {μ c : ℝ}

/-- All factorizations of the upper index share one constant, for every
translated half-open interval of width between N^(-2) and one. -/
theorem LevelMoment.levels (h : LevelMoment s ξ μ) (hs : Monotone s)
    (hg : MovingDimension.Growth s c) (hμ : 2 ≤ μ) :
    ∀ θ : ℝ, 0 < θ → θ < 1/μ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ K L : ℕ, K*L=N →
        ∀ u p : ℝ, 1/(N:ℝ)^2 ≤ p → p ≤ 1 →
          ∑ k ∈ range K, avg (fun y =>
            (SelbergArc.count (s ((k+1)*L) \ s (k*L)) ξ y u p -
              ((s ((k+1)*L) \ s (k*L)).card:ℝ)*p)^2) ≤
            C*(N:ℝ)^ε*((N:ℝ)^2*p + (N:ℝ)^(4-4*θ)*p^(2*θ)) := by
  intro θ hθ hθ' ε he
  have hθ1 : θ ≤ 1 := hθ'.le.trans ((div_le_one (by linarith)).mpr (by linarith))
  have he' : 0 < ε/2 := by positivity
  obtain ⟨D,hD,hM⟩ := h θ hθ hθ' (ε/2) he'
  have hsize : ∀ᶠ N : ℕ in atTop, ((s N).card:ℝ)/(N:ℝ)^2 ≤ c+1 :=
    hg.eventually (ge_mem_nhds (show c < c+1 by linarith))
  refine ⟨16 * ((c+1)^2 + 14*D), by positivity, ?_⟩
  filter_upwards [hM, hsize, SelbergArc.harmonic_small he', eventually_gt_atTop 0]
    with N hb hc hH hn K L hKL u p hp hp'
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hcard := (div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)).mp hc
  refine (level_avg_le (ξ := ξ) (D := D*(N:ℝ)^(ε/2)) hs hn hKL hp hp' u
    (by positivity) hθ.le hθ1 hcard (fun m hm => hb m hm K L hKL)).trans ?_
  exact mul_le_mul_of_nonneg_right (level_cost_le hn he hD (c+1) hH) (by positivity)

/-- A full dyadic level has 2^(a-i) consecutive blocks of width 2^i. -/
theorem listVariance_of_levelMoment (h : LevelMoment s ξ μ) (hs : Monotone s)
    (hg : MovingDimension.Growth s c) (hμ : 2 ≤ μ) :
    DyadicMax.ListVariance s ξ μ := by
  intro θ hθ hθ' ε he
  obtain ⟨C,hC,hV⟩ := h.levels hs hg hμ θ hθ hθ' ε he
  refine ⟨C,hC,?_⟩
  have ht : Tendsto (fun a : ℕ => (2:ℕ)^a) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually hV] with a ha i hi u p hp hp'
  have hKL : (2:ℕ)^(a-i) * 2^i = 2^a := by rw [← pow_add, Nat.sub_add_cancel hi]
  have hv := ha (2^(a-i)) (2^i) hKL u p (by simpa using hp) (by linarith)
  simpa [DyadicMax.profile] using hv

end BeyondBox.FrequencyWeights
