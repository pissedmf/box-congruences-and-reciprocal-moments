module

public import BeyondBox.FieldParameters.Chart
public import BeyondBox.FieldParameters.Rows
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import BeyondBox.FieldParameters.Assemble

/-!
# Positive Euler product and parameter asymptotic in the discriminant variable
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter ArithmeticFunction
open scoped Moebius

variable {τ ν X : Type*} {θ : ℝ} {m : ℕ} {connected : τ → Prop}

/-- At each scale there are finitely many test labels. All large enough
finite sets of primes and all sufficiently fine resolutions at those
primes read these same labels. -/
structure Charts (A : Parameters τ ν) (F : Local X) (G : Region θ) where
  chart : ℝ → ℕ → ℕ → Chart ν
  D : ℝ
  nonneg : 0 ≤ D
  integer : ∀ᶠ T : ℝ in atTop, ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
    (chart T k d).q ≤ A.bad * k ^ 3 * d ^ 2 ∧
    (chart T k d).IntegralReadings A G T D k d
  residues : ∀ᶠ T : ℝ in atTop, ∀ᶠ S : Finset Nat.Primes in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
      Nonempty ((chart T k d).LocalReadings A F S n k d)

variable {A : Parameters τ ν} {F : Local X} {G : Region θ}

def Charts.congruences (H : Charts A F G) : Congruences A F G where
  classes := fun T k d ↦ (H.chart T k d).classes A G T
  D := H.D
  nonneg := H.nonneg
  lattice := by
    filter_upwards [H.integer, eventually_ge_atTop (1:ℝ)] with T h hT
    intro k hk d hd he
    obtain ⟨hq, hi⟩ := h k hk d hd he
    exact ⟨hq, Chart.lattice hT hi⟩
  reading := by
    filter_upwards [H.residues] with T h
    filter_upwards [h] with S hS
    filter_upwards [hS] with n hn
    intro k hk d hd he
    obtain ⟨hl⟩ := hn k hk d hd he
    exact Chart.cylinder hl G T

/-- The main term uses unnormalised primitive masses on every local row. -/
theorem parameter_formula (h0 : 0 ≤ θ) (h1 : θ < 1)
    (H : Local.Bounds F A.bad G) (D : DepthRows F) (R : Refinement F)
    (W : F.Ordinary θ) (C : Charts A F G) (K : Cutoff A θ) (V : Fibres A m connected)
    {params : ℝ → Finset τ}
    (hp : ∀ᶠ T : ℝ in atTop, params T = (A.admissible T).filter connected) :
    0 < G.V / 2 * F.eulerI ∧
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ T : ℝ in atTop,
      |((params T).card : ℝ) - G.V / 2 * F.eulerI * T ^ 2| ≤ C₀ * T ^ (2 - σ θ) := by
  obtain ⟨⟨J⟩, hi, _⟩ := Local.positive_limits D R H W h0 h1
  exact ⟨mul_pos (half_pos G.Vpos) hi, connected_parameters h0 h1 H J C.congruences K V hp⟩

theorem discriminant_formula (hB : 0 < A.degree) (h0 : 0 ≤ θ) (h1 : θ < 1)
    (H : Local.Bounds F A.bad G) (D : DepthRows F) (R : Refinement F)
    (W : F.Ordinary θ) (C : Charts A F G) (K : Cutoff A θ) (V : Fibres A m connected)
    {params : ℝ → Finset τ}
    (hp : ∀ᶠ X : ℝ in atTop, ∀ t, t ∈ params X ↔ A.disc t ≤ X ∧ connected t) :
    0 < G.V / 2 * F.eulerI ∧
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ X : ℝ in atTop,
      |((params X).card : ℝ) - G.V / 2 * F.eulerI * X ^ (2 / A.degree)| ≤
        C₀ * X ^ ((2 - σ θ) / A.degree) := by
  let p := fun T ↦ (A.admissible T).filter connected
  obtain ⟨hpos, c, hc, he⟩ := parameter_formula h0 h1 H D R W C K V
    (params := p) (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hpos, c, hc, ?_⟩
  have ht := tendsto_rpow_atTop (by positivity : 0 < 1 / A.degree)
  filter_upwards [ht.eventually he, hp, eventually_ge_atTop (1:ℝ)] with X h hX h1
  have hs : p (X ^ (1 / A.degree)) = params X := by
    ext t
    unfold p
    rw [mem_filter, hX, A.mem_admissible _
      (Real.one_le_rpow h1 (by positivity : 0 ≤ 1 / A.degree)), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hB.ne', Real.rpow_one]
  rw [hs, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul (by positivity),
    show 1 / A.degree * ((2:ℕ):ℝ) = 2 / A.degree by push_cast; ring,
    show 1 / A.degree * (2 - σ θ) = (2 - σ θ) / A.degree by ring] at h
  exact h

end BeyondBox.FieldParameters

/-! ## The prime-by-prime input for the parameter theorem -/

namespace BeyondBox.FieldParameters

open Filter ArithmeticFunction
open scoped Moebius

variable {τ ν X : Type*} {θ : ℝ} {F : Local X}

/-- Sufficient congruence data. There are no joint sample estimates and no
error terms for any sieved sum. The only lattice bound is Davenport's
estimate for one ordinary translated lattice. -/
structure SieveData (A : Parameters τ ν) (G : Region θ) (D : DepthRows F) where
  table : ℝ → ℕ → ℕ → Register ν X
  cost : ℝ
  nonneg : 0 ≤ cost
  integer : ∀ᶠ T : ℝ in atTop, ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
    (table T k d).Z.q = A.bad * k ^ 3 * d ^ 2 ∧
    (table T k d).Integer A G T cost k d
  prime : ∀ᶠ T : ℝ in atTop, ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
    ∀ᶠ n : ℕ in atTop, (table T k d).Prime A D n k d

variable {A : Parameters τ ν} {G : Region θ} {D : DepthRows F}

def SieveData.charts (V : SieveData A G D) : Charts A F G where
  chart := fun T k d ↦ (V.table T k d).chart A.bad k d
  D := V.cost
  nonneg := V.nonneg
  integer := by
    filter_upwards [V.integer] with T hi
    intro k hk d hd he
    obtain ⟨hq, hr⟩ := hi k hk d hd he
    exact ⟨hq.le, (V.table T k d).integer_labels hq (mem_Icc.mp hk).1 he hr⟩
  residues := by
    filter_upwards [V.integer, V.prime] with T hi hp
    have hu : ∀ᶠ S : Finset Nat.Primes in atTop,
        ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), (V.table T k d).Z.U ⊆ S := by
      refine (eventually_all_finset _).mpr fun k _ ↦ (eventually_all_finset _).mpr fun d _ ↦ ?_
      exact eventually_ge_atTop _
    have hr : ∀ᶠ n : ℕ in atTop, ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
        (V.table T k d).Prime A D n k d := by
      refine (eventually_all_finset _).mpr fun k hk ↦ (eventually_all_finset _).mpr fun d hd ↦ ?_
      by_cases he : μ d = 0
      · exact Eventually.of_forall fun _ hn ↦ (hn he).elim
      · exact (hp k hk d hd he).mono fun _ h _ ↦ h
    filter_upwards [hu] with S hS
    filter_upwards [hr] with n hn
    intro k hk d hd he
    obtain ⟨hq, _⟩ := hi k hk d hd he
    exact ⟨(V.table T k d).local_labels (hn k hk d hd he) hq (mem_Icc.mp hk).1 he (hS k hk d hd)⟩

end BeyondBox.FieldParameters
