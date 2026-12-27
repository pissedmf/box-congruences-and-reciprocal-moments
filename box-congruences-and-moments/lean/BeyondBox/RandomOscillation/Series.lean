module

public import BeyondBox.ProductDensity.Bands
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The digit and first-difference columns in the infinite projection
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory BeyondBox.ProductDensity
open scoped Classical

namespace BeyondBox.RandomOscillation

variable {D : Type*} [Fintype D] {m : ℕ} {P : ℕ → ℝ}

/-- Use the unaltered first digit in both projection models. -/
def token (v : D ↪ ℝ) (dif : Bool) (d : ℕ → D) (k : ℕ) : ℝ :=
  v (d k) - if dif = true ∧ 0 < k then v (d (k-1)) else 0

lemma summable_digits (hP : Summable P) (v : D ↪ ℝ) (d : ℕ → D) :
    Summable (fun k => v (d k) * P k) := by
  obtain ⟨B,hB⟩ := (Set.finite_range v).isBounded.exists_norm_le
  refine Summable.of_norm_bounded (hP.norm.mul_left B) fun k => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _ (Set.mem_range_self _)) (norm_nonneg _)

/-- Telescoping the differences of products moves the difference to the
digits. The shifted sum is absolutely convergent and its initial term is zero. -/
lemma hasSum_token (hP : Summable P) (v : D ↪ ℝ) (dif : Bool) (d : ℕ → D) :
    HasSum (fun k => token v dif d k * P k) (project v dif P d) := by
  have h0 := summable_digits hP v d
  cases dif with
  | false => simpa [token, project, weight] using h0.hasSum
  | true =>
    have h1 := summable_digits ((summable_nat_add_iff 1).mpr hP) v d
    have h2 : HasSum (fun k => (if 0 < k then v (d (k-1)) else 0) * P k)
        (∑' k, v (d k) * P (k+1)) := by
      apply (hasSum_nat_add_iff' 1).mp
      simpa using h1.hasSum
    simp only [project, weight, ite_true, mul_sub, h0.tsum_sub h1]
    simpa only [token, true_and, sub_mul] using h0.hasSum.sub h2

/-- The scalar product at column `k`, for one fixed frequency vector. -/
def scalar (v : D ↪ ℝ) (dif : Bool) (w : Fin m → ℕ → D) (ξ : Fin m → ℝ) (k : ℕ) :=
  ∑ i, token v dif (w i) k * ξ i

lemma hasSum_scalar (hP : Summable P) (v : D ↪ ℝ) (dif : Bool)
    (w : Fin m → ℕ → D) (ξ : Fin m → ℝ) :
    HasSum (fun k => P k * scalar v dif w ξ k) (∑ i, project v dif P (w i) * ξ i) := by
  have h := hasSum_sum (s := (univ : Finset (Fin m)))
    (f := fun i k => token v dif (w i) k * P k * ξ i)
    (a := fun i => project v dif P (w i) * ξ i)
    (fun i _ => (hasSum_token hP v dif (w i)).mul_right (ξ i))
  refine h.congr_fun fun k => ?_
  rw [scalar, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma wave_neg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    wave (-(∑ i ∈ s, f i)) = ∏ i ∈ s, wave (-(f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [wave]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, neg_add, wave_add, ih]

open scoped Topology in
theorem phase_limit (hP : Summable P) (v : D ↪ ℝ) (dif : Bool)
    (w : Fin m → ℕ → D) (ξ : Fin m → ℝ) :
    Tendsto (fun n => wave (-(∑ k ∈ range n, P k * scalar v dif w ξ k))) atTop
      (𝓝 (∏ i, wave (-(project v dif P (w i) * ξ i)))) := by
  rw [← wave_neg_sum _ (fun i => project v dif P (w i) * ξ i)]
  exact (continuous_wave.tendsto _).comp (hasSum_scalar hP v dif w ξ).tendsto_sum_nat.neg

end BeyondBox.RandomOscillation
