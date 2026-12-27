module

public import BeyondBox.AdjacentWeights.Joint
public import BeyondBox.CommonFrequency.Fourier

/-!
# The weighted row and its exact variance
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.AdjacentWeights

section
open BeyondBox.Pairs.Targets

variable {q : ℕ} [Fact q.Prime]

def point (c : ZMod q) (u r : ℕ) : ZMod q := -(phase c u * (r : ZMod q))

def centered (c : ZMod q) (H K : ℕ) (b : ℕ → ℝ) (y : ZMod q) : ℂ :=
  (CommonFrequency.weighted (Icc 1 H) (Icc 1 K) (fun u => b u) (point c) H y -
    CommonFrequency.center (q := q) (Icc 1 H) (Icc 1 K) (fun u => b u) H) / K

/-- Variance over all q translations of the second interval. -/
def variance (c : ZMod q) (H K : ℕ) (b : ℕ → ℝ) :=
  (∑ y : ZMod q, ‖centered c H K b y‖^2) / (q : ℝ)

def amp (c : ZMod q) (H K : ℕ) (b : ℕ → ℝ) (k : ZMod q) :=
  ∑ u ∈ Icc 1 H, (b u : ℂ) * progression (phase c u * k) K

def spec (c : ZMod q) (H K : ℕ) (b : ℕ → ℝ) (k : ZMod q) :=
  ‖progression k H‖^2 * ‖amp c H K b k‖^2

theorem spec_nonneg (c : ZMod q) (H K : ℕ) (b : ℕ → ℝ) (k : ZMod q) :
    0 ≤ spec c H K b k := by unfold spec; positivity

theorem parseval (c : ZMod q) (H K : ℕ) (b : ℕ → ℝ) :
    variance c H K b =
      (∑ k ∈ univ.erase (0 : ZMod q), spec c H K b k) / ((q : ℝ)^2 * K^2) := by
  let f := fun u => (b u : ℂ)
  have he (k : ZMod q) : CommonFrequency.amplitude (Icc 1 H) (Icc 1 K) f (point c) k =
      amp c H K b k := by
    unfold CommonFrequency.amplitude amp
    apply sum_congr rfl
    intro u _
    congr 1
    unfold progression
    apply sum_congr rfl
    intro r _
    rw [point,neg_mul_neg]
    congr 1
    ring
  have hp := CommonFrequency.weighted_parseval (Icc 1 H) (Icc 1 K) f (point c) H
  simp only [he] at hp
  unfold variance centered spec
  simp only [norm_div,Complex.norm_natCast,div_pow,← sum_div]
  rw [div_right_comm,div_mul_eq_div_div]
  exact congrArg (fun z => z / (K : ℝ)^2) hp

theorem row_formula {H K : ℕ} (a : ZMod q) (ha : a ≠ 0) (hH : H < q) (hK : 0 < K)
    (b : ℕ → ℝ) (y : ZMod q) :
    centered (-a⁻¹) H K b y =
      (∑ u ∈ Icc 1 H, (b u : ℂ) * ∑ r ∈ Icc 1 K,
        ∑ v ∈ Icc 1 H, if a * (u : ZMod q) * (y + (v : ZMod q)) = (r : ZMod q)
          then (1 : ℂ) else 0) / K - ((∑ u ∈ Icc 1 H, (b u : ℂ)) * H / q) := by
  rw [centered,sub_div]
  congr 1
  · unfold CommonFrequency.weighted
    congr 1
    apply sum_congr rfl
    intro u hu
    obtain ⟨hi,hj⟩ := mem_Icc.mp hu
    have hne := cast_ne hi (hj.trans_lt hH)
    congr 1
    apply sum_congr rfl
    intro r _
    unfold CommonFrequency.hits
    apply sum_congr rfl
    intro v _
    have hh : a * (u : ZMod q) * point (-a⁻¹) u r = r := by
      rw [point,phase]
      field_simp
    have he : y + (v : ZMod q) = point (-a⁻¹) u r ↔
        a * (u : ZMod q) * (y + (v : ZMod q)) = (r : ZMod q) := by
      refine ⟨fun h => by rw [h,hh],fun h => mul_left_cancel₀ (mul_ne_zero ha hne) ?_⟩
      exact h.trans hh.symm
    simp only [he]
  · unfold CommonFrequency.center
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hk : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp

end

section
variable {q : ℕ} [Fact q.Prime]

/-- The centering term is exactly the translation average. -/
theorem centered_zero (c : ZMod q) (H K : ℕ) (b : ℕ → ℝ) :
    ∑ y : ZMod q, centered c H K b y = 0 := by
  let f := fun u => (b u : ℂ)
  let p := point c
  let s := Icc 1 H
  let t := Icc 1 K
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  unfold centered
  rw [← sum_div]
  suffices ∑ y : ZMod q, (CommonFrequency.weighted s t f p H y -
      CommonFrequency.center (q := q) s t f H) = 0 by
    exact (congrArg (fun z => z / (K : ℂ)) this).trans (zero_div _)
  apply mul_left_cancel₀ hq
  rw [mul_zero,mul_sum]
  simp only [CommonFrequency.weighted_fourier]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  rw [← mul_sum,CommonFrequency.orthogonal,ite_eq_right (mem_erase.mp hk).1,mul_zero]

theorem centered_sub (c : ZMod q) (H K : ℕ) (b d : ℕ → ℝ) (y : ZMod q) :
    centered c H K (fun u => b u - d u) y =
      centered c H K b y - centered c H K d y := by
  simp only [centered,CommonFrequency.weighted,CommonFrequency.center,
    Complex.ofReal_sub,sub_mul,sum_sub_distrib,sub_div]
  ring

theorem distance_eq (c : ZMod q) (H K : ℕ) (w : ℕ → ℝ) :
    (∑ y : ZMod q, ‖centered c H K w y - centered c H K 1 y‖^2) / (q : ℝ) =
      variance c H K (fun u => w u - 1) := by
  rw [variance]
  have h (y : ZMod q) : centered c H K (fun u => w u - 1) y =
      centered c H K w y - centered c H K 1 y := centered_sub c H K w 1 y
  simp only [h]

end

end BeyondBox.AdjacentWeights
