module

public import BeyondBox.ArithmeticChart.Systems
public import BeyondBox.Mixed.Cartesian

/-!
# The sparse bound for a full-column-rank product of affine forms
-/

@[expose] public section

noncomputable section

open Finset Matrix BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
  {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {pairs : Datum → Prop} {C : ι → ℝ} {K ε : ℝ}

def patterns (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  (Grid.simplex ι d).powerset.filter (fun Λ => Path.Window Λ ∧ Degree Λ d)

theorem in_patterns {p : ℕ} [Fact p.Prime] {M : Matrix σ ι (ZMod p)} (h : Mixed.Full M) (hd : 0 < Fintype.card σ) :
    Mixed.window M ∈ patterns ι (Fintype.card σ) := by
  have hw := Mixed.down h
  exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hw,hd,
    fun _ he => Grid.mem_simplex.mp (mem_filter.mp he).1,hw.axes⟩

/-- The only family of model hypotheses needed ranges over finitely many
windows determined by the two dimensions. All matrix entries and even
the zero patterns may vary with the prime. -/
theorem sparse_matrix (σ : Type*) [Fintype σ] (hd : 0 < Fintype.card σ)
    (hV : Truncated pairs)
    (hm : ∀ (Λ : Finset (ι → ℕ)) (hw : Path.Window Λ), Degree Λ (Fintype.card σ) →
      (single hw).Realizations pairs D (Fintype.card σ))
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles ι) C K) (he : 0 < ε) :
    ∃ B : ℝ, ∀ (p : ℕ) [Fact p.Prime] (M : Matrix σ ι (ZMod p)) (b : σ → ZMod p)
      (t : ZMod p), Mixed.Full M → t ≠ 0 →
      ∀ (S : ι → Finset (ZMod p)), (∀ i, (S i).Nonempty) →
      (∀ i, smallDoubling (S i) K) → ∀ E ⊆ box S,
      (∀ x ∈ E, (∏ i, (b i + (M *ᵥ x) i)) = t) →
      ∀ θ : ι → ℝ, (∀ i, 0 ≤ θ i) → ∑ i, Mixed.maximum M θ i ≤ 1 →
      (E.card : ℝ) ≤ B * ((box S).card : ℝ)^ε * ∏ j, max 1 ((S j).card / (p : ℝ)^(θ j)) := by
  let U := patterns ι (Fintype.card σ)
  have h₀ (Λ) (hΛ : Λ ∈ U) : ∃ (k : ℕ) (B : ℝ), ∀ (p : ℕ) [Fact p.Prime]
      (S : ι → Finset (ZMod p)), (∀ i, (S i).Nonempty) → (∀ i, smallDoubling (S i) K) →
      Comparison p (fun i => lifts (S i)) Λ k (B * ((box S).card : ℝ)^ε) := by
    obtain ⟨hw,hD⟩ := (mem_filter.mp hΛ).2
    exact scalar_residues hw hD hV (hm Λ hw hD) hc h he
  choose! k B hB using h₀
  refine ⟨∑ Λ ∈ U, |B Λ|,?_⟩
  intro p hp M b t hf ht S hn hs E hE hsol θ hθ hsum
  have hw := in_patterns hf hd
  have hu := Mixed.cartesian hf ht S hn (hB _ hw p S hn hs) hθ hsum E hE hsol
  have h₁ : B (Mixed.window M) ≤ ∑ Λ ∈ U, |B Λ| :=
    (le_abs_self _).trans (single_le_sum (f := fun Λ => |B Λ|) (fun _ _ => abs_nonneg _) hw)
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)))

end BeyondBox.ArithmeticChart
