module

public import BeyondBox.MomentGeometry.Counts
public import BoxMoments.Analysis.Profile

/-!
# Weighted profiles from two complementary fibre counts
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.MomentGeometry
open scoped Classical

namespace BeyondBox.ModularMoment

variable {ι A τ : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
  {pick : (ι → A) → Finset ι} {F : (ι → A) → τ} {B C : ℝ}

def restrict (I : Finset ι) (x : ι → A) : I → A := fun i => x i

def factor (I : Finset ι) (w : A → ℂ) (z : I → A) : ℂ := ∏ i, w (z i)

omit [Fintype ι] in
theorem factor_mass (I : Finset ι) (w : A → ℂ) :
    mass univ (factor I w) = mass univ w ^ I.card := by
  have h := Fintype.prod_sum (fun (_ : I) (z : A) => ‖w z‖ ^ 2)
  rw [prod_const, card_univ, Fintype.card_coe] at h
  simpa only [mass, factor, norm_prod, prod_pow] using h.symm

omit [Fintype A] in
theorem factor_split (I : Finset ι) (w : A → ℂ) (x : ι → A) :
    (∏ i, w (x i)) = factor Iᶜ w (restrict Iᶜ x) * factor I w (restrict I x) := by
  unfold factor restrict
  exact (prod_compl_mul_prod I (fun i => w (x i))).symm.trans
    (congrArg₂ (· * ·) (prod_finset_coe (fun i => w (x i)) Iᶜ).symm
      (prod_finset_coe (fun i => w (x i)) I).symm)

/-- The weight on the retained coordinates may repeat over completions.
The first bound controls precisely this multiplicity. -/
theorem completion_mass (h : Counts pick F B C) (I : Finset ι) (w : A → ℂ) :
    mass (fibre univ pick I) (fun x => factor I w (restrict I x)) ≤
      C * mass univ w ^ I.card := by
  rw [← factor_mass I]
  unfold mass
  rw [← sum_fiberwise _ (restrict I), mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hc : ((fibre (fibre univ pick I) (restrict I) y).card : ℝ) ≤ C := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.completion I y)
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2,hy⟩
  calc
    _ = ∑ _ ∈ fibre (fibre univ pick I) (restrict I) y, ‖factor I w y‖ ^ 2 := by
      exact sum_congr rfl fun x hx => by simp only [(mem_filter.mp hx).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

variable [Fintype τ] [DecidableEq τ]

/-- For a fixed omitted tuple, sum the squares on the power-sum fibres. -/
theorem slice (h : Counts pick F B C) (I : Finset ι) (w : A → ℂ)
    (z : ↥(Iᶜ) → A) :
    let E := fibre (fibre univ pick I) (restrict Iᶜ) z
    twoNorm univ (profile E F (fun x => ∏ i, w (x i))) ≤
      ‖factor Iᶜ w z‖ * √(B * mass E (fun x => factor I w (restrict I x))) := by
  intro E
  have hc (u : τ) : ((fibre E F u).card : ℝ) ≤ B := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.fibre I z u)
    intro x hx
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(mem_filter.mp hx).2,hz,hu⟩
  have hm : mass E (fun x => ∏ i, w (x i)) =
      ‖factor Iᶜ w z‖ ^ 2 * mass E (fun x => factor I w (restrict I x)) := by
    unfold mass
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    dsimp only
    rw [factor_split I, (mem_filter.mp hx).2, norm_mul, mul_pow]
  unfold twoNorm
  refine (Real.sqrt_le_sqrt (profile_bound E F _ hc)).trans_eq ?_
  rw [hm, mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy on the omitted coordinates, followed by the completion bound. -/
theorem class_energy (h : Counts pick F B C) (hB : 0 ≤ B) (I : Finset ι) (w : A → ℂ) :
    mass univ (profile (fibre univ pick I) F (fun x => ∏ i, w (x i))) ≤
      B * C * mass univ w ^ Fintype.card ι := by
  let E := fibre univ pick I
  let M (z : ↥(Iᶜ) → A) := mass (fibre E (restrict Iᶜ) z)
    (fun x => factor I w (restrict I x))
  have hm : ∑ z, M z ≤ C * mass univ w ^ I.card := by
    simp only [M, E, mass, fibre, sum_fiberwise]
    exact completion_mass h I w
  have hr : ∑ z, (√(B * M z)) ^ 2 ≤ B * (C * mass univ w ^ I.card) := by
    have hsq (z) := Real.sq_sqrt (mul_nonneg hB (show 0 ≤ M z from mass_nonneg _ _))
    simp_rw [hsq]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hm hB
  rw [← twoNorm_sq]
  have he := twoNorm_split univ E F (restrict Iᶜ) univ (fun _ _ => mem_univ _)
    (fun x => ∏ i, w (x i))
  refine (pow_le_pow_left₀ (twoNorm_nonneg _ _) (he.trans
    (sum_le_sum fun z _ => slice h I w z)) 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq univ (fun z => ‖factor Iᶜ w z‖)
    (fun z => √(B * M z))).trans ?_
  refine (mul_le_mul_of_nonneg_left hr (mass_nonneg _ _)).trans_eq ?_
  rw [factor_mass, ← card_add_card_compl I, pow_add]
  ring

/-- The sum over all possible index classes costs at most their count
in the norm. The energy loss is consequently at most the square. -/
theorem counts_energy (h : Counts pick F B C) (hB : 0 ≤ B) (hC : 0 ≤ C) (w : A → ℂ) :
    mass univ (profile univ F (fun x => ∏ i, w (x i))) ≤
      ((2 : ℝ) ^ Fintype.card ι)^2 * (B * C * mass univ w ^ Fintype.card ι) := by
  let M := B * C * mass univ w ^ Fintype.card ι
  have hm : 0 ≤ M := mul_nonneg (mul_nonneg hB hC) (pow_nonneg (mass_nonneg _ _) _)
  have he := twoNorm_split univ univ F pick univ (fun _ _ => mem_univ _)
    (fun x => ∏ i, w (x i))
  have hs : twoNorm univ (profile univ F (fun x => ∏ i, w (x i))) ≤
      (2 : ℝ) ^ Fintype.card ι * √M := by
    refine he.trans ((sum_le_sum (fun I _ => Real.sqrt_le_sqrt
      (class_energy h hB I w))).trans_eq ?_)
    simp [M, Fintype.card_finset]
  rw [← twoNorm_sq]
  refine (pow_le_pow_left₀ (twoNorm_nonneg _ _) hs 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hm]

end BeyondBox.ModularMoment
