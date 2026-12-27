module

public import BeyondBox.CommonFrequency.Meet
public import BeyondBox.CommonFrequency.Phase

/-!
# Preserving the sign up to the shared-frequency expansion
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {M Q q : ℕ} [NeZero Q] {α β : Type*}

theorem kernel_sum (s : Finset α) (t : Finset β) (c : β → ℂ)
    (A : α → ℂ) (b : β → α → ℂ) (K : α → α → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, K i j = ∑ r ∈ t, c r * (b r i * conj (b r j))) :
    ∑ i ∈ s, ∑ j ∈ s, K i j * A i * conj (A j) =
      ∑ r ∈ t, c r * (↑(‖∑ i ∈ s, b r i * A i‖ ^ 2) : ℂ) := by
  have h₁ (r : β) : c r * (↑(‖∑ i ∈ s, b r i * A i‖^2) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c r * (b r i * conj (b r j)) * A i * conj (A j) := by
    rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul]
    simp only [map_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [h₁]
  rw [sum_comm (s := t)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := t)]
  exact sum_congr rfl fun j hj => by rw [h i hi j hj,sum_mul,sum_mul]

theorem correlation_eq (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ZMod Q)
    (hs : ∀ i ∈ s, i.1 ∈ segmentN M) {D : ℝ} (hD : 0 ≤ D) (G : ℝ) (t : ZMod Q) :
    correlation s p D G t =
      ∑ k : ZMod (period M), ∑ d ∈ segmentN M, (diffCoeff M D k * divCoeff G d) *
        (energy s p (fun i => cutPhase k d i.1) t : ℂ) := by
  have hk (i) (hi : i ∈ s) (j) (hj : j ∈ s) := combined_filter D G hD (hs i hi) (hs j hj)
  unfold correlation
  rw [kernel_sum s (univ ×ˢ segmentN M)
    (fun r : ZMod (period M) × ℕ => diffCoeff M D r.1 * divCoeff G r.2)
    (fun i => char (p i*t)) (fun r i => cutPhase r.1 r.2 i.1)
    (fun i j => apart D i.1 j.1 * below G (i.1.gcd j.1))
    (fun i hi j hj => by rw [sum_product]; exact hk i hi j hj),sum_product]
  rfl

def signedMax (q Q z U M : ℕ) [NeZero Q] (k t : ZMod Q) : ℝ :=
  ∑ h : ZMod (period M), 2 * tariff h *
    ∑ d ∈ segmentN M, (d.divisors.card : ℝ) *
      maximal (sites Q z 0 U M) (invPhase Q z k) (idx (q+1)) (loc (q+1))
        (fun i => cutPhase h d i.1) t

theorem signedMax_nn (q z U M : ℕ) (k t : ZMod Q) :
    0 ≤ signedMax q Q z U M k t :=
  sum_nonneg fun h _ => mul_nonneg (mul_nonneg (by norm_num) (tariff_nonneg h))
    (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (maximal_nn _ _ _ _ _ _))

theorem correlation_le {l u m U : ℕ}
    (hl : l ≤ u) (hu : u ≤ U) (hm : m ≤ M) (hU : U ≤ q) (hM : M ≤ q)
    (z : ℕ) {D : ℝ} (hD : 0 ≤ D) (G : ℝ) (k t : ZMod Q) :
    ‖correlation (sites Q z l u m) (invPhase Q z k) D G t‖ ≤ signedMax q Q z U M k t := by
  have hs (i) (hi : i ∈ sites Q z l u m) : i.1 ∈ segmentN M :=
    Icc_subset_Icc le_rfl hm (mem_product.mp hi).1
  rw [correlation_eq _ _ hs hD]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ energy _ _ _ _ from sq_nonneg _),← mul_assoc]
  exact mul_le_mul (mul_le_mul (diffCoeff_le D h) (divCoeff_le G d)
    (norm_nonneg _) (mul_nonneg (by norm_num) (tariff_nonneg h)))
    (sites_energy _ _ _ hl hu hm (Nat.lt_succ_of_le hU) (Nat.lt_succ_of_le hM) Q z)
    (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (tariff_nonneg h)) (Nat.cast_nonneg _))

end BeyondBox.CommonFrequency
