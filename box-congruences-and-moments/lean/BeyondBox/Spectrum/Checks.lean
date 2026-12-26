module

public import BeyondBox.Spectrum.Control

/-!
# A summable test for any outer measure on the coefficients
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

variable {μ : OuterMeasure ℝ} {E : ℕ → Set ℝ} {f : ℕ → ℝ} {neg : Bool} {S T : ℕ → ℝ}

theorem eventually_clear (hf : Summable f) (hh : ∀ᶠ j : ℕ in atTop, 0 ≤ f j ∧
    μ (E j) ≤ ENNReal.ofReal (f j)) : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∉ E j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  have he : ∑' j : ℕ, μ (E (j+N)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (tsum_le_tsum fun j => (hN (j+N) (by omega)).2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (hN (j+N) (by omega)).1)
      ((summable_nat_add_iff N).mpr hf)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem (s:=fun j => E (j+N)) he] with x hx
  obtain ⟨M,hM⟩ := eventually_atTop.mp hx
  filter_upwards [eventually_ge_atTop (M+N)] with j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show N ≤ j by omega)
  exact hM k (by omega)

def failure (neg : Bool) (δ : ℝ) (N : ℕ) (p : ℝ) :=
  bad N (left neg p) p (δ*(N:ℝ)^2*p) ∩ Set.Ico (0:ℝ) 1

def events (γ δ : ℝ) (neg : Bool) (X : ℝ) (m : ℕ) :=
  ⋃ i ∈ mesh γ X, failure neg δ (size γ m) (width γ i)

def Test (μ : OuterMeasure ℝ) (γ δ : ℝ) (neg : Bool) (T : ℕ → ℝ) :=
  ∃ f : ℕ → ℝ, Summable f ∧ ∀ᶠ j : ℕ in atTop, 0 ≤ f j ∧
    ∀ m : ℕ, j ≤ m → m ≤ j+1 → μ (events γ δ neg (T j) m) ≤ ENNReal.ofReal (f j)

theorem Test.checks (h : Test μ γ δ neg T) :
    ∀ᵐ x ∂μ, x ∈ Set.Ico (0:ℝ) 1 → Checks x γ δ neg T := by
  obtain ⟨f,hf,hh⟩ := h
  let E j := events γ δ neg (T j) j ∪ events γ δ neg (T j) (j+1)
  have hu : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∉ E j := by
    refine eventually_clear (hf.add hf) ?_
    filter_upwards [hh] with j hj
    simp only [ENNReal.ofReal_add hj.1 hj.1]
    exact ⟨add_nonneg hj.1 hj.1,(measure_union_le ..).trans
      (add_le_add (hj.2 j le_rfl (by omega)) (hj.2 _ (by omega) le_rfl))⟩
  filter_upwards [hu] with x hx hu
  filter_upwards [hx] with j hj i hi
  have he (m : ℕ) (hn : ¬goodAt x γ δ neg m i) : x ∈ events γ δ neg (T j) m :=
    Set.mem_iUnion₂.mpr ⟨i,hi,not_not.mp hn,hu⟩
  exact ⟨by_contra fun hn => hj (.inl (he j hn)),by_contra fun hn => hj (.inr (he _ hn))⟩

theorem test_control (h : ∀ k neg, ∃ T, Fits (base k) S T ∧
    Test μ (base k) (tolerance k) neg T) :
    ∀ᵐ x ∂μ, x ∈ Set.Ico (0:ℝ) 1 → Controls x S := by
  choose T ht hf using h
  have ha := ae_all_iff.mpr fun k => ae_all_iff.mpr fun neg => (hf k neg).checks
  filter_upwards [ha] with x hx hu
  exact control fun k neg => ⟨_,ht k neg,hx k neg hu⟩

end Spectrum

end BeyondBox.Pairs
