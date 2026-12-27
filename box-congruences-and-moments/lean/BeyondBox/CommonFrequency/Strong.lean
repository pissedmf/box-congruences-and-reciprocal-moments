module

public import BeyondBox.CommonFrequency.Transfer
public import BeyondBox.CommonFrequency.Bundle
public import BeyondBox.CommonFrequency.Cap

/-!
# Conditional subset estimates and local averages for inverse multipliers
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q g z H K r : ℕ} {A : Finset ℕ} {D : ℝ} [NeZero q]

theorem packet_data (hK : K ≤ H) (hH : H ≤ q) (hk : H*K ≤ q)
    (z : ℕ) (hg : g ∈ q.divisors) :
    let U := offset g z H
    let M := K/g
    let Q := q/g
    0 < Q ∧ Q ∣ q ∧ M ≤ U ∧ U ≤ q ∧ U*M ≤ 2*Q := by
  intro U M Q
  have hp := Nat.pos_of_mem_divisors hg
  have hd := Nat.dvd_of_mem_divisors hg
  refine ⟨Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hd) hp,Nat.div_dvd_of_dvd hd,
    (Nat.div_le_div_right hK).trans (offset_bounds hp z H).2,(offset_small hp z H).trans hH,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hp
  unfold Q
  rw [mul_left_comm g 2,Nat.mul_div_cancel' hd]
  exact (shifted_product hp hK z).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hk)

/-- The square-root subset improvement. The first window can be translated
when the product estimate is available. For the initial window all
arithmetic except the character-sum bound is unconditional. -/
theorem subset_average (hd : Loss q D) (hχ : CharBound q D) (hz : z=0 ∨ BoxBound q D)
    (hr : 0 < r) (hrK : r ≤ K) (hK : K ≤ H) (hH : H ≤ q) (hk : H*K ≤ q)
    (hscale : (H:ℝ)^2*K ≤ D*q*r^2) (ha : Reduced q A)
    (x : ℕ → Choice) (hx : ∀ a ∈ A, (x a).valid H r K) :
    ∑ a ∈ A, V q z a (x a) ≤ 1032 * D^11 * (A.card + Real.sqrt (q*(A.card:ℝ))) := by
  refine packet_transfer hd hr hK (scale_short hr hrK hscale) ha
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) x hx ?_
  intro g hg d hD
  let T := (q/g)/d
  by_cases hT' : 1 < T
  · have : NeZero T := ⟨by omega⟩
    obtain ⟨hQ,hq,hu,hU,hprod⟩ := packet_data hK hH hk z hg
    have hT : T ∣ q/g := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hD)
    have hq' := hT.trans hq
    have hz' : z/g=0 ∨ BoxBound q D := hz.imp (fun h => by rw [h,Nat.zero_div]) id
    have hm := bundle_mixed hd hχ hq' hT' ha (z/g) H
      (peak_total hd hT hQ hu hU hprod _) (by positivity)
      (peak_cap hd hT hq (Nat.le_of_dvd (NeZero.pos q) hq') hT' hU hu _ hz')
    have hc := scale_class hd hr hrK hK hscale hg z
    exact hm.trans (mixed_cost hd.nn hc.1 hc.2 q A.card)
  · have ht : ¬1 < (q/g)/d := hT'
    simp only [bundle,dite_eq_right ht,sum_const_zero]
    have hn := hd.nn
    positivity


end BeyondBox.CommonFrequency
