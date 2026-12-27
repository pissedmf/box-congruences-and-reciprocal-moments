module

public import BeyondBox.RankGrid.Haar
public import BeyondBox.TwistParameters.Model
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A fixed geometric family for the two canonical-height brackets
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter MeasureTheory BeyondBox.TwistParameters BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankGrid

open scoped Pointwise

abbrev RealPair := ℝ × ℝ

def embed (v : Vector) : RealPair := ((v.1:ℝ), (v.2:ℝ))

def rho (p : RealPair) := Real.sqrt (p.1^2 + p.2^2)

theorem rho_scale {c : ℝ} (hc : 0 ≤ c) (p : RealPair) : rho (c • p) = c * rho p := by
  simp only [rho, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]

theorem coor (p : RealPair) : |p.1| ≤ rho p ∧ |p.2| ≤ rho p := by
  simp only [rho, ← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff (by positivity : 0 ≤ p.1^2+p.2^2)]
  exact ⟨le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)⟩

def dot (l p : RealPair) := l.1*p.1 + l.2*p.2

def val (f : ℤ[X]) (n : ℕ) (p : RealPair) : ℝ := form f n p.1 p.2

def clip (f : ℤ[X]) (n : ℕ) (positive : Bool) (critical : Prop) (s : ℝ)
    (p : RealPair) : Prop :=
  val f n p ≠ 0 ∧ (positive = true → 0 < val f n p) ∧
    (critical → |val f n p| ≤ s^2)

/-- Half-open angular sector, disk, sign test and optional homogeneous cut. -/
def region (f : ℤ[X]) (n : ℕ) (positive : Bool) (critical : Prop)
    (lo hi : RealPair) (R s : ℝ) : Set RealPair :=
  {p | p ≠ 0 ∧ 0 ≤ dot lo p ∧ 0 < dot hi p ∧ rho p ≤ R ∧ clip f n positive critical s p}

/-- Single translates of scalar planar lattices in a fixed semialgebraic family.
This is the two-dimensional specialization of Barroero and Widmer, Theorem 1.3. -/
def BW (f : ℤ[X]) (n : ℕ) : Prop :=
  ∃ C : ℝ, 4 ≤ C ∧ ∀ (positive : Bool) (critical : Prop)
    (lo hi : RealPair) (R s T P : ℝ), 0 < T → 0 ≤ R → T*R ≤ P →
    let W := T • region f n positive critical lo hi R s
    ∀ D : Finset Vector, (∀ v, v ∈ D ↔ embed v ∈ W) →
      PlaneLattice D (volume.real W) P C

/-- Polar coordinates and the half-open assignment of each direction at
resolution L. The integration law is for arbitrary bounded radial functions. -/
structure Angular {A : Type} [MeasurableSpace A] (σ : Measure A) where
  angle : RealPair → A
  scale : ∀ T : ℝ, 0 < T → ∀ p, angle (T • p) = angle p
  polar : ∀ E, MeasurableSet E → ∀ h : A → ℝ, Measurable h →
    ∀ B : ℝ, (∀ a, 0 ≤ h a ∧ h a ≤ B) →
    volume.real {p | p ≠ 0 ∧ angle p ∈ E ∧ rho p ≤ h (angle p)} =
      ∫ a in E, (h a)^2/2 ∂σ
  H : ℝ
  nonneg : 0 ≤ H
  sectors : ℝ → Finset ℕ
  label : ℝ → A → ℕ
  lo : ℝ → ℕ → RealPair
  hi : ℝ → ℕ → RealPair
  count : ∀ L, 1 ≤ L → ((sectors L).card:ℝ) ≤ H * L
  cover : ∀ L, 1 ≤ L → ∀ a, label L a ∈ sectors L
  measurable : ∀ L, 1 ≤ L → ∀ i, MeasurableSet {a | label L a = i}
  wedge : ∀ L, 1 ≤ L → ∀ i ∈ sectors L, ∀ p : RealPair, p ≠ 0 →
    (label L (angle p) = i ↔ 0 ≤ dot (lo L i) p ∧ 0 < dot (hi L i) p)

variable {A : Type} [MeasurableSpace A] {σ : Measure A} {L : ℝ}

def Angular.sector (G : Angular σ) (L : ℝ) (i : ℕ) : Set A := {a | G.label L a = i}

/-- The angular ceiling encodes the real form inequality up to the fixed disk. -/
structure Ceiling (G : Angular σ) (f : ℤ[X]) (n : ℕ) (positive : Bool) (critical : Prop)
    (disk : ℝ) (limit : ℕ → A → ℝ) : Prop where
  meas : ∀ s, Measurable (limit s)
  nonneg : ∀ s a, 0 ≤ limit s a
  test : ∀ s : ℕ, 0 < s → ∀ p : RealPair, p ≠ 0 → rho p ≤ disk →
    (rho p ≤ limit s (G.angle p) ↔ clip f n positive critical s p)

theorem area {G : Angular σ} {f : ℤ[X]} {n s i : ℕ} {positive : Bool} {critical : Prop}
    {disk R : ℝ} {limit : ℕ → A → ℝ} (Z : Ceiling G f n positive critical disk limit)
    (hL : 1 ≤ L) (hi : i ∈ G.sectors L) (hs : 0 < s) (hR : 0 ≤ R) (hB : R ≤ disk) :
    volume.real (region f n positive critical (G.lo L i) (G.hi L i) R s) =
      ∫ a in G.sector L i, Polar.slice R (limit s a) ∂σ := by
  let h (a) := min R (limit s a)
  have he : region f n positive critical (G.lo L i) (G.hi L i) R s =
      {p | p ≠ 0 ∧ G.angle p ∈ G.sector L i ∧ rho p ≤ h (G.angle p)} := by
    ext p
    simp only [region,Angular.sector,h,Set.mem_ofPred_eq,le_min_iff]
    by_cases h0 : p = 0
    · simp [h0]
    rw [G.wedge L hL i hi p h0]
    by_cases hr : rho p ≤ R
    · rw [Z.test s hs p h0 (hr.trans hB)]
      tauto
    simp [hr]
  rw [he]
  exact G.polar _ (G.measurable L hL i) h (measurable_const.min (Z.meas s)) R
    fun a => ⟨le_min hR (Z.nonneg _ _),min_le_left _ _⟩

end BeyondBox.RankGrid
