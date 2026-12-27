module

public import BeyondBox.ProductDensity.Mesh
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Disintegration and simultaneous interpolation on all compact boxes
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace BeyondBox.ProductDensity

/-- Geometric decay ratio with the exact exponent used in the mesh argument. -/
def ratio (m : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ ((m : ℝ)⁻¹)

theorem ratio_pos (m : ℕ) : 0 < ratio m := by unfold ratio; positivity

theorem ratio_pow {m : ℕ} (hm : 0 < m) : ratio m ^ m = (2 : ℝ)⁻¹ :=
  Real.rpow_inv_natCast_pow (by norm_num) hm.ne'

theorem ratio_lt_one {m : ℕ} (hm : 0 < m) : ratio m < 1 := by
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

theorem half_le_ratio {m : ℕ} (hm : 0 < m) : (2 : ℝ)⁻¹ ≤ ratio m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  simpa only [ratio, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
    (show 0 < (2 : ℝ)⁻¹ by norm_num) (by norm_num) (inv_le_one_of_one_le₀ h)

theorem le_ratio_pow {m n : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ^ m < ((2 : ℝ) ^ n)⁻¹) : x ≤ ratio m ^ n := by
  by_contra! h
  have h' := pow_le_pow_left₀ (pow_nonneg (ratio_pos m).le n) h.le m
  rw [← pow_mul, Nat.mul_comm, pow_mul, ratio_pow hm, inv_pow] at h'
  exact hx.not_ge h'

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]

/-- Only a countable mesh event is pulled out of the conditional measures. -/
theorem conditional_mesh {ι : Type*} {β : Measure B} {κ : Kernel B Ω} [IsMarkovKernel κ]
    {m C : ℕ} {S : ℕ → Finset ι} {F : ℕ → ι → Ω → ℂ}
    (hm : 0 < m) (hcard : ∀ n, (S n).card ≤ C * 64 ^ n)
    (hmeas : ∀ n i, Measurable (F n i))
    (hmom : ∀ᵐ b ∂β, ∀ᶠ n in atTop, ∀ i ∈ S n,
      Integrable (fun ω ↦ ‖F n i ω‖ ^ m) (κ b) ∧
      (∫ ω, ‖F n i ω‖ ^ m ∂κ b) ≤ ((2 : ℝ) ^ n)⁻¹ ^ 8) :
    ∀ᵐ ω ∂(κ ∘ₘ β), ∀ᶠ n in atTop, ∀ i ∈ S n, ‖F n i ω‖ ≤ ratio m ^ n := by
  apply Measure.ae_comp_of_ae_ae
  · let E (n : ℕ) := {ω | ∀ i ∈ S n, ‖F n i ω‖ ≤ ratio m ^ n}
    have hE : ∀ n, MeasurableSet (E n) := by
      intro n
      simp only [E, ofPred_forall]
      exact MeasurableSet.biInter (S n).countable_toSet
        fun i _ ↦ measurableSet_le (hmeas n i).norm measurable_const
    have he : {ω | ∀ᶠ n in atTop, ∀ i ∈ S n, ‖F n i ω‖ ≤ ratio m ^ n} =
        ⋃ N : ℕ, ⋂ n ≥ N, E n := by
      ext ω
      simp [E, eventually_atTop]
    rw [he]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ hE n
  filter_upwards [hmom] with b hb
  filter_upwards [ae_small_mesh hcard hb] with ω hω
  filter_upwards [hω] with n hn
  exact fun i hi ↦ le_ratio_pow hm (hn i hi)

/-- Local uniform bounds on all sufficiently large bands. -/
def Decay (m : ℕ) (F : ℕ → ℝ → ℂ) : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ A → ‖F n x‖ ≤ C * ratio m ^ n

/-- A single mesh theorem covers the line and compact families of directions. -/
theorem uniform_decay {β : Measure B} {κ : Kernel B Ω} [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) (T : ℕ → Set ℝ) (hT : ∀ A, ∀ t ∈ T A, |t| ≤ A)
    (F : ℕ → ℝ → ℝ → Ω → ℂ) (hF : ∀ n x t, Measurable (F n x t))
    (hlip : ∀ᵐ ω ∂(κ ∘ₘ β), ∃ L : ℝ, 0 ≤ L ∧ ∀ n x y t u,
      ‖F n x t ω - F n y u ω‖ ≤ L * 4 ^ n * (|x-y| + |t-u|))
    (hmom : ∀ A, ∀ᵐ b ∂β, ∀ᶠ n in atTop, ∀ x, ∀ t ∈ T A,
      Integrable (fun ω ↦ ‖F n x t ω‖ ^ m) (κ b) ∧
      (∫ ω, ‖F n x t ω‖ ^ m ∂κ b) ≤ ((2 : ℝ) ^ n)⁻¹ ^ 8) :
    ∀ᵐ ω ∂(κ ∘ₘ β), ∀ A, ∀ t ∈ T A, Decay m (fun n x ↦ F n x t ω) := by
  rw [ae_all_iff]
  unfold Decay
  -- Avoid intersecting over directions. We intersect over the two integer box sizes.
  intro A
  suffices hh : ∀ᵐ ω ∂(κ ∘ₘ β), ∀ a : ℕ, ∀ t ∈ T A, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ a → ‖F n x t ω‖ ≤ C * ratio m ^ n by
    exact hh.mono fun _ h t ht a ↦ h a t ht
  rw [ae_all_iff]
  intro a
  choose X hX₀ hX hX' using fun n ↦ finite_mesh {x : ℝ | |x| ≤ a} a n (fun _ hx ↦ hx)
  choose U hU₀ hU hU' using fun n ↦ finite_mesh (T A) A n (hT A)
  let S := fun n ↦ (X n) ×ˢ (U n)
  have hc : ∀ n, (S n).card ≤ (2 * a + 1) * (2 * A + 1) * 64 ^ n := by
    intro n
    rw [show (S n).card = (X n).card * (U n).card by exact Finset.card_product _ _]
    refine (Nat.mul_le_mul (hX n) (hU n)).trans (le_of_eq ?_)
    rw [mul_mul_mul_comm, ← mul_pow, show (8 : ℕ) * 8 = 64 by norm_num]
  have hmesh := conditional_mesh (κ := κ) (β := β) (F := fun n (i : ℝ × ℝ) ↦ F n i.1 i.2)
    hm hc (fun n i ↦ hF n i.1 i.2) (by
      filter_upwards [hmom A] with b hb
      filter_upwards [hb] with n hn
      exact fun i hi ↦ hn i.1 i.2 (hU₀ n i.2 (Finset.mem_product.mp hi).2))
  filter_upwards [hmesh, hlip] with ω hω hL
  obtain ⟨L, hL, hLip⟩ := hL
  intro t ht
  refine ⟨2*L + 1, by positivity, ?_⟩
  filter_upwards [hω] with n hn
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hX' n x hx
  obtain ⟨u, hu, htu⟩ := hU' n t ht
  calc
    _ ≤ ‖F n x t ω - F n y u ω‖ + ‖F n y u ω‖ := norm_le_norm_sub_add _ _
    _ ≤ L * 4 ^ n * ((8 : ℝ)⁻¹ ^ n + (8 : ℝ)⁻¹ ^ n) + ratio m ^ n :=
      add_le_add ((hLip n x y t u).trans
        (mul_le_mul_of_nonneg_left (add_le_add hxy htu) (by positivity)))
        (hn (y,u) (Finset.mem_product.mpr ⟨hy, hu⟩))
    _ = 2*L * ((2 : ℝ)⁻¹) ^ n + ratio m ^ n := by
      rw [show (2 : ℝ)⁻¹ = 4 * 8⁻¹ by norm_num, mul_pow]
      ring
    _ ≤ (2*L + 1) * ratio m ^ n := by
      rw [add_mul, one_mul]
      gcongr
      exact half_le_ratio hm

end BeyondBox.ProductDensity
