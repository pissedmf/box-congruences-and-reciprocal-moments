module

public import BeyondBox.Hooley.Delta
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A finite harmonic comparison for the sieve main term
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.Hooley

open Size

def density (n : ℕ) : ℝ := ∏ p ∈ (n+1).primesBelow, (1 - (p:ℝ)⁻¹)

theorem density_pos (n : ℕ) : 0 < density n := by
  refine prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
  exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt

theorem density_harmonic (n : ℕ) :
    density n * ∑ i ∈ segmentN n, (i:ℝ)⁻¹ ≤ 1 := by
  let f : ℕ →* ℝ :=
    ⟨⟨fun i => (i:ℝ)⁻¹,by simp⟩,by intros; simp [mul_comm]⟩
  have h : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric h (n+1)).2
  let u : ↥(segmentN n) → (n+1).smoothNumbers := fun i =>
    ⟨i.1,Nat.mem_smoothNumbers_of_lt (mem_Icc.mp i.2).1 (Nat.lt_succ_iff.mpr (mem_Icc.mp i.2).2)⟩
  have hu : Function.Injective u := fun i j hij => Subtype.ext (congrArg (fun z : (n+1).smoothNumbers => z.1) hij)
  have hp : ∀ i : (n+1).smoothNumbers, 0 ≤ f i := fun i => by
    change 0 ≤ (i.val:ℝ)⁻¹
    positivity
  have he := hs.summable.sum_le_tsum ((segmentN n).attach.image u) (fun a _ => hp a)
  rw [hs.tsum_eq,prod_inv_distrib,sum_image hu.injOn] at he
  rw [mul_comm,← le_div_iff₀ (density_pos n),one_div]
  rw [← sum_attach (segmentN n) (fun i : ℕ => (i:ℝ)⁻¹)]
  exact he

theorem segment_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ segmentN n, f i = ∑ i ∈ range n, f (i+1) := by
  symm
  refine sum_bij (fun i _ => i+1) (fun i h => mem_Icc.mpr ⟨by omega,mem_range.mp h⟩)
    (fun _ _ _ _ h => Nat.add_right_cancel h) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨hj,hn⟩ := mem_Icc.mp hj
  exact ⟨j-1,mem_range.mpr (by omega),by omega⟩

theorem harmonic_comparison {n : ℕ} {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ k ≤ n, ∑ i ∈ segmentN k, f i ≤ k*C) :
    density n * ∑ i ∈ segmentN n, f i / i ≤ C := by
  have h : ∀ k ≤ n, ∑ i ∈ range k, f (i+1) ≤ ∑ _i ∈ range k, C := by
    intro k hk
    rw [← segment_sum,sum_const,card_range,nsmul_eq_mul]
    exact hf k hk
  let g : ℕ → ℝ := fun i => ((i+1:ℕ):ℝ)⁻¹
  have hg : 0 ≤ g := fun i => by change 0 ≤ ((i+1:ℕ):ℝ)⁻¹; positivity
  have ht : Antitone g := by
    intro i j hij
    unfold g
    gcongr
  have he := sum_mul_le_sum_mul_of_sum_range_le h hg (ht.antitoneOn _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (density_harmonic n) hc).trans_eq (one_mul C))
  rw [mul_assoc,mul_comm _ C,segment_sum,segment_sum,Finset.mul_sum _ _ C]
  simp_rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left he (density_pos n).le

end BeyondBox.Hooley
