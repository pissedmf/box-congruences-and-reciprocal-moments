module

public import BeyondBox.CrossBase.Main

/-!
# From a selected set of triples to positive regular mass
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistCrossing

open BeyondBox.CrossBase BeyondBox.TwistAsymptotic

variable {A B : ℤ} {P : ℕ} {s : Scale} {K X μ : ℝ} {n : ℕ}

/-- A set already screened for common and reciprocal primes.
The earlier screening occurs in the construction of this set. -/
def screened {mass : ℝ} (S : Finset Triple) (hm : 2 * mass ≤ (S.card : ℝ))
    (hp : 0 < mass) : Moduli Triple mass where
  all := S
  common := ∅
  inversePrimes := fun _ => 0
  nonneg := fun _ _ => le_rfl
  mean := hm
  overlap := by simp; positivity
  weighted := by simp; positivity

theorem screened_sub {mass : ℝ} (S : Finset Triple) (hm : 2 * mass ≤ (S.card : ℝ))
    (hp : 0 < mass) : (screened S hm hp).selected ⊆ S := by
  intro z hz
  simp only [Moduli.selected, mem_filter, mem_sdiff] at hz
  exact hz.1.1

abbrev Counts (P : ℕ) (s : Scale) :=
  RegularCensus Row Unit s.t s.W (64 * (P : ℝ)^2)

theorem expectation {z : Triple} (hz : Good A B P s z) (hk : 1 ≤ K) (hp : 0 < P)
    (hμ0 : 0 < μ) (hμ : μ * (64 * (P : ℝ)^2) ≤ 1) :
    μ * s.t ^ 1000 * s.W / s.R ^ 2 ≤ K * s.H * s.W / ((P : ℝ)^2 * (z.q : ℝ)^2) := by
  have ht := zero_lt_one.trans_le s.start
  have hw := (pow_pos ht 498).trans_le s.w
  have hr := (pow_pos ht 500).trans_le s.r
  have hq := hr.trans_le hz.q
  rw [Scale.H, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ μ * s.t ^ 1000 * s.W * ((P : ℝ)^2 * (8*s.R)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hq.le hz.qlt.le 2) (sq_nonneg _)) (by positivity)
    _ = μ * (64 * (P : ℝ)^2) * (s.t ^ 1000 * s.W * s.R^2) := by ring
    _ ≤ K * (s.t ^ 1000 * s.W * s.R^2) :=
      mul_le_mul_of_nonneg_right (hμ.trans hk) (by positivity)
    _ = _ := by ring

/-- The count field must be total on all triples. Outside the selected
set the data can be extended by any one of the selected counts. -/
theorem regular_rows (hk : 1 ≤ K) (hp : 0 < P) (hμ0 : 0 < μ)
    (hμ : μ * (64 * (P : ℝ)^2) ≤ 1) {mass : ℝ} (hm : 0 < mass)
    (C : Moduli Triple mass) (hg : ∀ z ∈ C.selected, Good A B P s z)
    (hc : ∀ z : Triple, Good A B P s z → Census A B K P s z) :
    ∃ r : Triple → Counts P s,
      (∀ z ∈ C.selected, μ * s.t^1000 * s.W / s.R^2 ≤ (r z).T) ∧
      ∀ y ∈ C.selected.sigma (fun z => (r z).survives), Valid A B K P s y := by
  have hpos : 0 < C.selected.card := by exact_mod_cast hm.trans_le C.mass
  obtain ⟨z₀, hz₀⟩ := card_pos.mp hpos
  have h (z : Triple) : ∃ r : Counts P s, z ∈ C.selected →
      μ * s.t^1000 * s.W / s.R^2 ≤ r.T ∧
      ∀ x ∈ r.survives, Regular A B K P s z x := by
    by_cases hz : z ∈ C.selected
    · obtain ⟨r, he, hv⟩ := hc z (hg z hz)
      exact ⟨r, fun _ => ⟨(expectation (hg z hz) hk hp hμ0 hμ).trans_eq he.symm, hv⟩⟩
    · obtain ⟨r, _⟩ := hc z₀ (hg z₀ hz₀)
      exact ⟨r, fun h' => False.elim (hz h')⟩
  choose r hr using h
  refine ⟨r, fun z hz => (hr z hz).1, ?_⟩
  intro y hy
  obtain ⟨hz, hx⟩ := mem_sigma.mp hy
  exact ⟨hg y.1 hz, (hr y.1 hz).2 y.2 hx⟩

end BeyondBox.TwistCrossing
