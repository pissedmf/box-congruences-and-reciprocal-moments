module

public import BeyondBox.Cut.Regular

/-!
# Determinant-normalized partitions in every prime characteristic

Lemma 6 of A06 follows from the two lattice comparisons and the finite
cut theorem. Any nonnegative upper bound L for all determinant degrees
can be used. No maximizer among rational subspaces has to be chosen.
-/

@[expose] public section

noncomputable section

open Finset Module BoxMoments
open scoped Classical

namespace BeyondBox.Cut

def geometric (n : ℕ) : ℝ := max 1 <|
  (range (n+1)).sup' (by simp) fun k =>
    max (Lattice.smallVolume k)⁻¹ (Lattice.largeVolume n k)

theorem one_le_geometric (n : ℕ) : 1 ≤ geometric n := le_max_left _ _

theorem geometric_bounds {n k : ℕ} (hk : k ≤ n) :
    (Lattice.smallVolume k)⁻¹ ≤ geometric n ∧ Lattice.largeVolume n k ≤ geometric n := by
  rw [← max_le_iff]
  exact (le_sup' (fun k => max (Lattice.smallVolume k)⁻¹ (Lattice.largeVolume n k))
    (mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)

theorem log_cost {P L : ℝ} {r n : ℕ} (hp : 1 ≤ P) (hl : 0 ≤ L)
    (he : P ≤ geometric n * Real.exp L) :
    (3:ℝ)^n * cost r P ≤
      (3^n * geometric n * (1 + Real.log (geometric n))^r) * Real.exp L * (1+L)^r := by
  have h1 := one_le_geometric n
  have hc := zero_lt_one.trans_le h1
  have h2 := Real.log_nonneg hp
  have h3 := Real.log_nonneg h1
  have h4 := Real.log_le_log (zero_lt_one.trans_le hp) he
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h4
  have hd : 1 + Real.log P ≤ (1 + Real.log (geometric n)) * (1+L) := by
    nlinarith [mul_nonneg h3 hl]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul he (pow_le_pow_left₀ (by linarith) hd r) (by positivity) (by positivity))
      (by positivity : 0 ≤ (3:ℝ)^n)).trans_eq ?_
  rw [mul_pow]
  ring

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {p : ℕ} [Fact p.Prime] (a : (ι → ℤ) →+ (κ → ZMod p))

/-- Uniform formulation of Lemma 6. The index gives disjoint half-open
pieces on restriction to the original grid. The bound on new determinants
holds for every shortened edge box as well. -/
theorem determinant_partition (h : Widths ι) {t L : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 ≤ L)
    (hL : ∀ U, IsZLattice ℝ (h.lattice U) → h.score U a t ≤ Real.exp L)
    {r : ℕ} (hr : 2 * overhead (Fintype.card ι) *
      ratio (depth (Fintype.card ι) (Fintype.card ι)) ^ r ≤ 1) :
    let n := Fintype.card ι
    ∃ g : Widths ι, g.grid ⊆ h.grid ∧
      (∀ x ∈ h.grid, ∃! u : Tiles.index h.side g.side, x - offset g u ∈ g.grid) ∧
      ((Tiles.index h.side g.side).card : ℝ) ≤
        (3^n * geometric n * (1 + Real.log (geometric n))^r) * Real.exp L * (1+L)^r ∧
      ∀ e : Widths ι, e.grid ⊆ g.grid → ∀ U, IsZLattice ℝ (e.lattice U) →
        e.score U a t ≤ geometric n * threshold n n := by
  let n := Fintype.card ι
  have hdim (U : Submodule ℝ (Space ι)) : finrank ℝ U ≤ n :=
    U.finrank_le.trans_eq finrank_euclideanSpace
  have hp := one_le_phi h.grid_nonempty a t
  obtain ⟨V,hV,hb⟩ := h.phi_le a 0 ht ht'
  rw [phi_translate] at hb
  have he : phi h.grid a t ≤ geometric n * Real.exp L := hb.trans
    (mul_le_mul (geometric_bounds (hdim V)).2 (hL _ hV) (h.score_pos _ _ _).le
      (zero_le_one.trans (one_le_geometric _)))
  obtain ⟨g,C,hs,hcov,hc,hg⟩ := prime_cover a ht hr h 0
  rw [phi_translate] at hc hg
  refine ⟨g,hs,fun x hx => partition x hx g,?_,?_⟩
  · exact (tile_count hs hcov).trans
      ((mul_le_mul_of_nonneg_left hc (by positivity)).trans (log_cost hp hl he))
  · intro e hsub U hU
    have hdet := e.determinant_le U a 0 t
    rw [phi_translate] at hdet
    exact hdet.trans (mul_le_mul (geometric_bounds (hdim U)).1
      ((phi_mono hsub a t).trans hg) (phi_nonneg _ _ _) (zero_le_one.trans (one_le_geometric _)))

end BeyondBox.Cut
