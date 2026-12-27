module

public import BeyondBox.SparseApplications.Independent

/-!
# The monomial-by-monomial hypothesis for unrelated sets
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Curves
open scoped Classical

namespace BeyondBox.SparseApplications

open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K ε : ℝ} {D d r : ℕ}
  {p : ℕ} [Fact p.Prime]

def windows (ι : Type*) [Fintype ι] [DecidableEq ι] (D : ℕ) :=
  (BoxMoments.Grid.simplex ι D).powerset.filter Path.Window

def feasible (S : ι → Finset (ZMod p)) (D : ℕ) :=
  (BoxMoments.Grid.simplex ι D).filter fun e => budget e (lengths S) univ ≤ p

theorem feasible_mem (hD : 0 < D) {S : ι → Finset (ZMod p)}
    (hs : ∀ i, (S i).Nonempty) : feasible S D ∈ windows ι D := by
  have h : Path.Window (BoxMoments.Grid.simplex ι D) := BoxMoments.Grid.simplex_window hD
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_,?_⟩
  · intro e he f hf
    obtain ⟨he,hh⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨h.down _ he _ hf,le_trans ?_ hh⟩
    exact prod_le_prod₀ (fun i _ => pow_nonneg (Nat.cast_nonneg _) _) (fun i _ => pow_le_pow_right₀
      (Nat.one_le_cast.mpr (hs i).card_pos) (hf i))
  intro i
  refine mem_filter.mpr ⟨h.axes i,?_⟩
  rw [budget,prod_eq_single_of_mem i (mem_univ _)]
  · have h' : (S i).card ≤ p := by simpa [ZMod.card] using card_le_univ (S i)
    simpa [lengths] using (Nat.cast_le.mpr h' : ((S i).card : ℝ) ≤ p)
  intro j _ hji
  simp [hji]

/-- The comparison constant is uniform even though the admissible
window can vary with the prime and the side lengths. -/
theorem sparse_curve (d r : ℕ) (hD : 0 < D) (hK : 0 ≤ K) (he : 0 ≤ ε)
    (h : ∀ Λ ∈ windows ι D, ComparisonFor Λ d K ε) :
    ∃ B : ℝ, ∀ (p : ℕ) [Fact p.Prime] (F : Equations ι p),
      CurveData F d r → (∀ Q ∈ F, Q.totalDegree ≤ D) →
      ∀ S : ι → Finset (ZMod p), (∀ i, (S i).Nonempty) →
      (∀ i, ((S i+S i).card : ℝ) ≤ K * (S i).card) →
      (∀ Q ∈ F, ∀ e ∈ Q.support, ∏ i, ((S i).card : ℝ) ^ (e i) ≤ p) →
      ∀ E ⊆ box S, (∀ x ∈ E, Root F x) →
        CurveBound F S E (B * ((box S).card : ℝ)^ε) := by
  choose b hb using fun Λ : windows ι D =>
    independent r hK he (mem_filter.mp Λ.property).2 (h _ Λ.property)
  have hs : BoxMoments.Grid.simplex ι D ∈ windows ι D :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),BoxMoments.Grid.simplex_window hD⟩
  obtain ⟨L,_,hL⟩ := exists_max_image univ b ⟨⟨_,hs⟩,mem_univ _⟩
  refine ⟨b L,?_⟩
  intro p hp F G hf S hs hd hm E hE hx
  let Λ : windows ι D := ⟨feasible S D,feasible_mem hD hs⟩
  have hw : ∀ Q ∈ F, BoxMoments.Grid.Supported Λ.val Q := by
    intro Q hQ
    rw [supported_iff]
    exact fun e he => mem_filter.mpr
      ⟨supported_iff.mp (BoxMoments.Grid.simplex_supported (hf Q hQ)) e he,hm Q hQ e he⟩
  have hfit : Path.Fits Λ.val (lengths S) p := fun _ h => (mem_filter.mp h).2
  exact (hb Λ p F G hw S hs hd hfit E hE hx).mono
    (mul_le_mul_of_nonneg_right (hL Λ (mem_univ _)) (by positivity))

end BeyondBox.SparseApplications
