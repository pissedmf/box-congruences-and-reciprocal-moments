module

public import BeyondBox.FieldParameters.Bridge
public import BeyondBox.FieldParameters.Area
public import BeyondBox.FieldParameters.Presentation
public import BeyondBox.FieldParameters.LocalChart

/-!
# Connected specializations in the unbranched open of a fixed cover
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter BranchFactors BoxMoments.Geometry

variable {τ ν X ι : Type*} [Fintype ι] {m B : ℕ}
    {A : Parameters τ ν} {R : Reduced τ} {pairs : Datum → Prop}
    {F : Local X} {G : Region (2 * (m : ℝ) / B)} {connected : τ → Prop}

/-- The Vojta, local specialization, geometry and thin-set inputs are explicit.
The power saving and the Euler limit are conclusions. -/
theorem connected_specializations (Z : Cover R ι m B) (hv : Truncated pairs) (M : Models pairs R)
    (deg : A.degree = (B : ℝ)) (height : ∀ t, A.H t = R.h t)
    (disc : ∀ t, A.disc t = (Z.disc t : ℝ)) (excess : ∀ t, (A.K t : ℝ) = R.K t)
    (H : Local.Bounds F A.bad G) (D : DepthRows F) (E : Refinement F)
    (W : F.Ordinary (2 * (m:ℝ) / B)) (C : SieveData A G D) (V : Fibres A m connected)
    {params : ℝ → Finset τ}
    (hp : ∀ᶠ X : ℝ in atTop, ∀ t, t ∈ params X ↔ (Z.disc t : ℝ) ≤ X ∧ connected t) :
    0 < G.V / 2 * F.eulerI ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ X : ℝ in atTop,
      |((params X).card : ℝ) - G.V / 2 * F.eulerI * X ^ (2 / (B : ℝ))| ≤
        c * X ^ ((2 - (1 - 2 * (m:ℝ) / B) / 2000) / B) := by
  obtain ⟨hb, h0, h1⟩ := cover_parameters Z
  have ha : 0 < A.degree := deg.symm ▸ hb
  have hk := Cutoff.of_cover Z hv M deg height disc excess
  have he : ∀ᶠ X : ℝ in atTop, ∀ t, t ∈ params X ↔ A.disc t ≤ X ∧ connected t := by
    filter_upwards [hp] with x hx t
    rw [disc, hx]
  have h := discriminant_formula ha h0 h1 H D E W C.charts hk V he
  rw [deg] at h
  exact h

namespace Canonical

variable {Z : Cover R ι m B} {hv : Truncated pairs} {M : Models pairs R} {b : ℕ}
    {hb : 0 < b} {hz : Z.bad ∣ b}

def count (Z : Cover R ι m B) (hv : Truncated pairs) (M : Models pairs R)
    (connected : τ → Prop) (X : ℝ) : ℕ := ((discBall Z hv M X).filter connected).card

theorem connected_count (H : Local.Bounds F b G) (D : DepthRows F) (E : Refinement F)
    (W : F.Ordinary (2 * (m:ℝ) / B)) (I : Inputs Z hv M hb hz G D)
    (V : Fibres (model Z hv M hb hz) m connected) :
    0 < G.V / 2 * F.eulerI ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ X : ℝ in atTop,
      |(count Z hv M connected X : ℝ) - G.V / 2 * F.eulerI * X ^ (2 / (B : ℝ))| ≤
        c * X ^ ((2 - (1 - 2 * (m:ℝ) / B) / 2000) / B) := by
  refine connected_specializations (A := model Z hv M hb hz) Z hv M
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) H D E W I.sieveData V
    (params := fun X ↦ (discBall Z hv M X).filter connected) ?_
  exact Eventually.of_forall fun _ _ ↦ by simp [discBall]

open MeasureTheory

theorem haar_count {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)]
    (μ : ∀ p, Measure (Y p)) [∀ p, IsFiniteMeasure (μ p)]
    (v d : ∀ p, Y p → ℕ)
    (H : Local.Bounds F b G) (D : DepthRows F) (E : Refinement F)
    (W : F.Ordinary (2 * (m:ℝ) / B)) (I : Inputs Z hv M hb hz G D)
    (U : ∀ p, Realization E p (μ p) (fun y ↦ localWeight B p (v p y) (d p y)))
    (V : Fibres (model Z hv M hb hz) m connected) :
    let c₀ := G.V / 2 * ∏' p, ∫ y, localWeight B p (v p y) (d p y) ∂μ p
    0 < c₀ ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ X : ℝ in atTop,
      |(count Z hv M connected X : ℝ) - c₀ * X ^ (2 / (B : ℝ))| ≤
        c * X ^ ((2 - (1 - 2 * (m:ℝ) / B) / 2000) / B) := by
  obtain ⟨_, h₀, h₁⟩ := cover_parameters Z
  have he := connected_count H D E W I V
  rw [euler_integral μ B v d U D H h₀ h₁] at he
  exact he

open ArithmeticFunction
open scoped Moebius

/-- The connected-parameter statement for local functions. The finite
approximants, product estimates, sieve and both tails are derived in the proof. -/
theorem parameter_theorem {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)]
    {M₀ : ∀ p, Measure (Y p)} [∀ p, IsFiniteMeasure (M₀ p)]
    (U : Family X M₀ m B b) (hg : U.loss hb ≤ G.C)
    (J : Coordinates τ) (table : ℝ → ℕ → ℕ → Register (Vector τ) X)
    (cost : ℝ) (hc : 0 ≤ cost)
    (arch : ∀ᶠ T : ℝ in atTop, (plane Z hv M hb hz J).Unrestricted G (wholeBox R T) T cost)
    (classes : ∀ᶠ T : ℝ in atTop, ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
      Precision Z J (table T k d) T b k d ∧ Nonempty (LocalChart U (table T k d) k d))
    (V : Fibres (model Z hv M hb hz) m connected) :
    let c₀ := G.V / 2 * ∏' p, ∫ y, localWeight B p ((U.place p).v y) ((U.place p).d y) ∂M₀ p
    0 < c₀ ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ X : ℝ in atTop,
      |(count Z hv M connected X : ℝ) - c₀ * X ^ (2 / (B : ℝ))| ≤
        c * X ^ ((2 - (1 - 2 * (m:ℝ) / B) / 2000) / B) := by
  have hpr : ∀ᶠ T : ℝ in atTop, ∀ k ∈ cuts (L T), ∀ d ∈ cuts (L T), μ d ≠ 0 →
      Precision Z J (table T k d) T b k d := by
    filter_upwards [classes] with T ht k hk d hd he using (ht k hk d hd he).1
  let I : Inputs Z hv M hb hz G U.depths :=
    ⟨J, table, cost, hc, arch, hpr, by
      filter_upwards [classes] with T ht k hk d hd he
      obtain ⟨W⟩ := (ht k hk d hd he).2
      exact W.eventually_prime (model Z hv M hb hz) rfl rfl⟩
  exact haar_count M₀ (fun p ↦ (U.place p).v) (fun p ↦ (U.place p).d) (U.bounds hb G hg) U.depths U.refinement
    (U.ordinary hb) I U.realization V

end Canonical

end BeyondBox.FieldParameters
