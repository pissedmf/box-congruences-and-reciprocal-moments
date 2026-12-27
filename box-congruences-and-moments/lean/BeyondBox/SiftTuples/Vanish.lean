module

public import BeyondBox.SiftTuples.Discard

/-!
# A common prime divisor annihilates both model masses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Filter Topology

theorem model_vanishes {N p : ℕ} {s : ℤ} (hp : Nat.Prime p) (hd : p ∣ N)
    (hs : (p:ℤ) ∣ s) : model N s = 0 := by
  have h₀ : weightFactor N s p = 0 := by simp [weightFactor, hp, hd, hs]
  have h : HasProd (weightFactor N s) 0 := by
    change Tendsto (fun T : Finset ℕ => ∏ j ∈ T, weightFactor N s j) atTop (𝓝 0)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨{p}, fun T ht => ?_⟩)
    exact (prod_eq_zero (ht (mem_singleton_self p)) h₀).symm
  exact h.tprod_eq

variable {ι : Type*} [Fintype ι] {q : ℕ} {s : ℤ}

theorem model_inadmissible (hq : ¬q.Coprime s.natAbs) (x : ι → ℕ) :
    modelOnBox q s x = 0 := by
  obtain ⟨p,hp,hq',hs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hq
  have hps : (p:ℤ) ∣ s := by
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact hs
  exact model_vanishes hp (dvd_mul_of_dvd_left hq' _) hps

theorem inadmissible_marginal {γ : Type*} (hq : ¬q.Coprime s.natAbs)
    (A : Finset γ) (f : (ι → ℕ) → γ) (μ : γ → ℝ) (a b : ι → ℕ) :
    (∑ y ∈ A, |push (box a b) f (modelOnBox q s) y -
      volume a b * singularSeries q s (Fintype.card ι) * μ y|) = 0 := by
  simp [push, model_inadmissible hq, singularSeries, hq]

end BeyondBox.SiftTuples
