module

public import BeyondBox.MarkedComparison.Subdivide
public import BeyondBox.MarkedComparison.Cover

/-!
# Dyadic geometry for applying the analytic inputs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

variable {ι κ ζ γ : Type*} [Fintype ι] [Fintype κ]

private theorem band_product {Y X : ℕ} (hX : 0 < X)
    {j : ι → ℕ} {p : ι → ℕ} (hp : ∀ i, p i ∈ dyadicBand Y (j i))
    (ht : ∑ i, (2:ℝ)^(j i+1) ≤ log X) :
    ∏ i, p i ≤ X := by
  have hn (i : ι) := (band_prime (hp i)).pos
  have hv : 0 < ∏ i, p i := prod_pos fun i _ => hn i
  have he : log (∏ i, (p i:ℝ)) ≤ log X := by
    rw [log_prod fun i _ => by exact_mod_cast (hn i).ne']
    exact (sum_le_sum fun i _ => (mem_filter.mp (hp i)).2.2.2).trans ht
  rw [← Nat.cast_prod,log_le_log_iff (by exact_mod_cast hv) (by exact_mod_cast hX)] at he
  exact_mod_cast he

namespace Chart

/-- Arithmetic geometry of one selected list and its adaptive cells. -/
structure Geometry (T : Chart ι κ ζ γ) (s : ℤ) (X w : ℕ) where
  Y : ℕ
  j : Option ι → ℕ
  residue : ℕ
  divisions : ℕ
  origin : ℝ
  windows : ℕ
  F : ℝ
  hX : 0 < X
  hF : 0 ≤ F
  hY : Y ≤ 2^divisions
  band : T.P = fun i => dyadicBand Y (j i)
  distinct : Function.Injective j
  small_residue : residue < 4
  congruent : ∀ i, j i % 4 = residue
  above : ∀ i, log w ≤ (2:ℝ)^(j i)
  logWidth : ∑ i, (2:ℝ)^(j i+1) ≤ log X
  base_pos : 0 < origin
  upper : origin * 2^windows ≤ (X:ℝ) + s
  hC : ∀ z ∈ T.Z, ((T.C z).card : ℝ) ≤ F
  hc : ∀ z ∈ T.Z, ∀ c ∈ T.C z, T.R z c * T.g z ≤ X
  range : ∀ z ∈ T.Z, ∀ c ∈ T.C z, ∀ p ∈ T.values z c,
    origin < (T.total z p:ℝ) + s ∧ (T.total z p:ℝ) + s ≤ origin * 2^windows

namespace Geometry

variable {T : Chart ι κ ζ γ} {s : ℤ} {X w : ℕ} (G : T.Geometry s X w)

include G in
theorem products (p : Option ι → ℕ) (hp : p ∈ T.multipliers) : ∏ i, p i ≤ X := by
  unfold multipliers at hp
  rw [G.band] at hp
  exact band_product G.hX (Fintype.mem_piFinset.mp hp) G.logWidth

include G in
theorem others (p : ι → ℕ) (hp : p ∈ rest T.P) : ∏ i, p i ≤ X := by
  unfold rest at hp
  rw [G.band] at hp
  apply band_product (j := fun i => G.j (some i)) G.hX (Fintype.mem_piFinset.mp hp)
  have h := G.logWidth
  rw [Fintype.sum_option] at h
  exact (le_add_of_nonneg_left (by positivity)).trans h

def indices := pieceIndices (dyadicBand G.Y (G.j none)) G.divisions

theorem indices_le : G.indices.card ≤ G.divisions :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range _)

end Geometry
end Chart

end BeyondBox.MarkedComparison
