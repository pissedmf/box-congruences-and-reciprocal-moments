module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Polynomial tests for multiple Dirichlet series
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology

/-- Coordinates after moving the closed positive orthant into the unit cube. -/
def expCoord {n : ℕ} (t : Fin n → ℝ) (i : Fin n) := Real.exp (- t i)

/-- Laplace transform tested at positive integer vectors. -/
def moment {n : ℕ} (k : Fin n → ℕ) (t : Fin n → ℝ) : ℝ :=
  ∏ i, Real.exp (-((k i : ℝ) + 1) * t i)

variable {n : ℕ}

theorem moment_pos (k : Fin n → ℕ) (t : Fin n → ℝ) : 0 < moment k t :=
  prod_pos fun _ _ => Real.exp_pos _

theorem moment_succ (k : Fin n → ℕ) (j : Fin n) (t : Fin n → ℝ) :
    moment (fun i => if i = j then k i + 1 else k i) t =
      moment k t * expCoord t j := by
  unfold moment
  have he : expCoord t j = ∏ i, if i = j then expCoord t j else 1 := by simp
  rw [he, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hij : i = j
  · subst i
    simp only [ite_true, Nat.cast_add, Nat.cast_one, expCoord, ← Real.exp_add]
    congr 1
    ring
  · simp [hij]

def orthant (n : ℕ) : Set (Fin n → ℝ) := Set.Ici 0

theorem orthant_volume (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (orthant n) =
      Measure.pi (fun _ : Fin n => volume.restrict (Set.Ici (0:ℝ))) := by
  rw [volume_pi, ← Measure.restrict_pi_pi]
  congr 1
  ext t
  simp [orthant, Pi.le_def]

theorem integrable_moment (k : Fin n → ℕ) :
    Integrable (moment k) (volume.restrict (orthant n)) := by
  rw [orthant_volume]
  exact Integrable.fintype_prod (f := fun i x => Real.exp (-((k i:ℝ)+1) * x))
    (fun i => Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0))

theorem integral_moment (k : Fin n → ℕ) :
    (∫ t in orthant n, moment k t) = ∏ i, ((k i:ℝ)+1)⁻¹ := by
  unfold moment
  rw [orthant_volume,
    integral_fintype_prod_eq_prod (fun i x => Real.exp (-((k i:ℝ)+1) * x))]
  apply prod_congr rfl
  intro i _
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity))]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

variable {V : Type*} [MeasurableSpace V] {μ : ℝ → Measure V} {ν : Measure V}

/-- Integrability and convergence on a single test function. -/
structure Tests (μ : ℝ → Measure V) (ν : Measure V) (f : V → ℝ) : Prop where
  target : Integrable f ν
  source : ∀ᶠ X in atTop, Integrable f (μ X)
  limit : Tendsto (fun X => ∫ x, f x ∂μ X) atTop (𝓝 (∫ x, f x ∂ν))

theorem Tests.add {f g : V → ℝ} (hf : Tests μ ν f) (hg : Tests μ ν g) :
    Tests μ ν (fun x => f x + g x) where
  target := hf.target.add hg.target
  source := (hf.source.and hg.source).mono fun _ h => h.1.add h.2
  limit := by
    rw [integral_add hf.target hg.target]
    refine (hf.limit.add hg.limit).congr' ?_
    filter_upwards [hf.source, hg.source] with X hX hY using (integral_add hX hY).symm

theorem Tests.const_mul {f : V → ℝ} (hf : Tests μ ν f) (c : ℝ) :
    Tests μ ν (fun x => c * f x) where
  target := hf.target.const_mul _
  source := hf.source.mono fun _ h => h.const_mul _
  limit := by
    simp only [integral_const_mul]
    exact hf.limit.const_mul _

def coord (j : Fin n) : C(Fin n → ℝ, ℝ) := ⟨fun t => t j, continuous_apply _⟩

def generated (n : ℕ) := Algebra.adjoin ℝ (Set.range (coord (n := n)))

theorem generated_separates (n : ℕ) : (generated n).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (mt funext hxy)
  exact ⟨coord i, ⟨_, Algebra.subset_adjoin (Set.mem_range_self i), rfl⟩, hi⟩

variable {ρ : ℝ → Measure (Fin n → ℝ)} {σ : Measure (Fin n → ℝ)}

/-- Polynomials in the transformed coordinates are tested by shifting the integer parameters. -/
theorem polynomial_tests (h : ∀ k, Tests ρ σ (moment k))
    {p : C(Fin n → ℝ, ℝ)} (hp : p ∈ generated n) :
    Tests ρ σ (fun x => p (expCoord x) * moment 0 x) := by
  let good (f : (Fin n → ℝ) → ℝ) :=
    ∀ k, Tests ρ σ (fun x => f x * moment k x)
  have aux : ∀ f, good f → good (fun x => p (expCoord x) * f x) := by
    unfold generated at hp
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨i, rfl⟩ := hp
      intro f hf k
      convert hf (fun j => if j = i then k j + 1 else k j) using 1
      ext x
      rw [moment_succ]
      change expCoord x i * f x * moment k x = _
      ring
    | algebraMap r =>
      intro f hf k
      convert (hf k).const_mul r using 1
      ext x
      change r * f x * moment k x = _
      ring
    | add p q _ _ ihp ihq =>
      intro f hf k
      convert (ihp f hf k).add (ihq f hf k) using 1
      ext x
      simp only [add_apply, add_mul]
    | mul p q _ _ ihp ihq =>
      intro f hf k
      simp only [mul_apply, mul_assoc]
      simpa only [mul_assoc] using ihp _ (ihq f hf) k
  have h1 : good (fun _ => 1) := by simpa [good] using h
  simpa using aux _ h1 0

end BeyondBox.TwistDirections
