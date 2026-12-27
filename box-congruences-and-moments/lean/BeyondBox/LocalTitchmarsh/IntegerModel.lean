module

public import BeyondBox.SiftTuples.Tail
public import BeyondBox.MarkedComparison.EulerLimit
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The marked integer weight equals the infinite product used by the model
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Filter Topology
open BeyondBox.MarkedComparison
open BeyondBox.SiftTuples (weightFactor goodWeight unitWeight weight_tail)

variable {s : ℤ} {n : ℕ}

theorem model_factor (hn : n.Coprime s.natAbs) {p : ℕ} (hp : p.Prime) :
    weightFactor n s p = localWeight p (n * s.natAbs) := by
  have hc (h : p ∣ s.natAbs) : ¬p ∣ n := fun hd =>
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hd, h⟩ hn
  by_cases hs : p ∣ s.natAbs
  · simp [weightFactor, hp, Int.natCast_dvd, hs, hc hs, localWeight, hp.dvd_mul, goodWeight]
  · simp [weightFactor, hp, Int.natCast_dvd, hs, localWeight, hp.dvd_mul, unitWeight,
      goodWeight, density, one_div, inv_pow]

theorem small_product_eq (f : ℕ → ℝ) (w : ℕ) (h : ∀ p, ¬ Nat.Prime p → f p = 1) :
    ∏ p ∈ small w, f p = ∏ p ∈ range (w + 1), f p := by
  exact prod_subset (fun _ ht => mem_range.mpr (Nat.lt_succ_of_le (small_mem.mp ht).2))
    (fun p ht hs => h p (fun hp => hs (small_mem.mpr ⟨hp, Nat.le_of_lt_succ (mem_range.mp ht)⟩)))

theorem model_prefix (hn : n.Coprime s.natAbs) (w : ℕ) :
    model (small w) s n = ∏ p ∈ range (w + 1), weightFactor n s p := by
  rw [model, ite_eq_left hn, ← small_product_eq (weightFactor n s) w
    (fun p hp => by simp [weightFactor, hp])]
  exact prod_congr rfl fun _ h => (model_factor hn (small_prime _ h)).symm

/-- Equality of two definitions, including common prime factors, zero local factors,
negative shifts and all large primes. -/
theorem integerWeight_eq (hn : 0 < n) (hs : 0 < s.natAbs) :
    integerWeight s n = BeyondBox.SiftTuples.model n s := by
  have hl := model_limit (s := s) (Nat.mul_pos hn hs)
  by_cases hc : n.Coprime s.natAbs
  · obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt n (show (1:ℕ) < 2 by decide)
    have hs' : s ≠ 0 := by omega
    have ht := (weight_tail hs hs' le_rfl hn hr).multipliable.hasProd.tendsto_prod_nat
    have hu : Tendsto (fun r : ℕ => n * s.natAbs + r + 1) atTop atTop := by
      exact tendsto_atTop_mono (f := id) (fun r => by dsimp; omega) tendsto_id
    refine tendsto_nhds_unique hl ((ht.comp hu).congr ?_)
    intro r
    exact (model_prefix hc _).symm
  · obtain ⟨p, hp, hd, hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have ht : BeyondBox.SiftTuples.model n s = 0 :=
      tprod_of_exists_eq_zero ⟨p, by simp [weightFactor, hp, hd, Int.natCast_dvd, hf]⟩
    rw [ht]
    exact tendsto_nhds_unique hl (tendsto_const_nhds.congr fun r => by simp [model, hc])

theorem weight_vanishes (hc : ¬n.Coprime s.natAbs) : integerWeight s n = 0 := by
  simp [integerWeight, model, hc]

end BeyondBox.LocalTitchmarsh
