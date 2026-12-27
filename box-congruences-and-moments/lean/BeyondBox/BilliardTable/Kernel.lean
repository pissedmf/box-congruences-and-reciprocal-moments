module

public import BeyondBox.BilliardTable.Walk
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cutting a bridge and estimating the two cost kernels
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw

variable {m j r h : ℕ} {A : ℝ}

theorem tilt_sum (s : Finset (Counts m)) (z : ℝ) :
    ∑ n ∈ s, weight n * exp (z * used n m) ≤ exp (m * (exp z - 1)) := by
  let N := (s.image (fun n => used n m)).sup id + 1
  have hs : s ⊆ Fintype.piFinset (fun _ => range N) := by
    intro n hn
    apply Fintype.mem_piFinset.mpr
    intro k
    have h : n k ≤ used n m := by
      rw [used_all]
      exact single_le_sum (fun i _ => Nat.zero_le (n i)) (mem_univ k)
    exact mem_range.mpr (Nat.lt_succ_of_le (h.trans (le_sup (f := id)
      (mem_image_of_mem (fun n => used n m) hn))))
  let p (_ : Fin m) (a : ℕ) : ℝ := exp z ^ a / a.factorial
  have eq (n : Counts m) : weight n * exp (z * used n m) =
      exp (-(m : ℝ)) * ∏ i, p i (n i) := by
    rw [weight_exact, mul_comm z, exp_natCast_mul, used_all, ← prod_pow_eq_pow_sum]
    simp only [p, prod_div_distrib]
    ring
  simp_rw [eq]
  rw [← mul_sum, mul_sub, mul_one, sub_eq_neg_add, exp_add, exp_natCast_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg
    fun _ _ => by unfold p; positivity)).trans ?_
  rw [← prod_univ_sum _ p, ← Fin.prod_const m]
  exact prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => by unfold p; positivity)
    fun i _ => Real.sum_le_exp_of_nonneg (exp_pos z).le N

theorem tilt_bound (s : Finset (Counts r)) (hs : ∀ n ∈ s, FromHeight h n) :
    ∑ n ∈ s, weight n ≤ exp (r / 8000 - h / 100 : ℝ) := by
  let z : ℝ := 1 / 100
  have hu : exp z - 1 - z ≤ 1 / 8000 := by
    have he := exp_bound_div_one_sub_of_interval (x := z) (by unfold z; norm_num)
      (by unfold z; norm_num)
    unfold z at *
    norm_num at he
    linarith
  apply le_of_mul_le_mul_right _ (exp_pos (z * (((r+h : ℕ) : ℝ))))
  rw [sum_mul, ← exp_add]
  refine le_trans ?_ ((tilt_sum s z).trans ?_)
  · exact sum_le_sum fun n hn => by rw [(hs n hn).2]
  rw [exp_le_exp, Nat.cast_add]
  have hh := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) r)
  unfold z at *
  linarith

theorem bridge_split (b : Ballot A) (s : Finset (Counts (j+r)))
    (hs : ∀ n ∈ s, Return n ∧ height n j = h) :
    (∑ n ∈ s, weight n ≤ A * ((h:ℝ)+1) * decay j * (A * (h+1:ℝ) * decay r)) ∧
    (∑ n ∈ s, weight n ≤ A * ((h:ℝ)+1) * decay j * exp (r / 8000 - h / 100 : ℝ)) := by
  let t := s.image (front (j := j))
  let u := s.image (back (j := j))
  have ht : ∀ n ∈ t, Above n ∧ height n j = h := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    constructor
    · intro k hk
      rw [used_front v hk]
      exact (hs v hv).1.1 k (by omega)
    · rw [height, used_front v le_rfl]
      exact (hs v hv).2
  have hu : ∀ n ∈ u, FromHeight h n := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    obtain ⟨⟨hv₁,hv₂⟩,h₃⟩ := hs v hv
    have h₄ := hv₁ j (by omega)
    unfold height at h₃
    constructor
    · intro k hk
      have e := hv₁ (j+k) (by omega)
      rw [used_back] at e
      omega
    rw [used_back] at hv₂
    omega
  have hi : ∑ n ∈ s, weight n ≤ (∑ n ∈ t, weight n) * (∑ n ∈ u, weight n) := by
    let f (n : Counts (j+r)) := (front (j := j) n, back (j := j) n)
    let g (p : Counts j × Counts r) := weight p.1 * weight p.2
    have hm : s.image f ⊆ t ×ˢ u := by
      intro p hp
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_image_of_mem _ hn, mem_image_of_mem _ hn⟩
    rw [show (∑ n ∈ s, weight n) = ∑ p ∈ s.image f, g p from by
      rw [sum_image (split_injective (j := j) (r := r)).injOn]
      exact sum_congr rfl fun n _ => split_weight n]
    refine (sum_le_sum_of_subset_of_nonneg hm
      (fun p _ _ => mul_nonneg (weight_pos _).le (weight_pos _).le)).trans_eq ?_
    rw [sum_product, sum_mul]
    exact sum_congr rfl fun n _ => (mul_sum u weight (weight n)).symm
  have hp := b.forward t ht
  have hn := sum_nonneg (s := u) (fun n _ => (weight_pos n).le)
  have hh := (sum_nonneg (s := t) (fun n _ => (weight_pos n).le)).trans hp
  exact ⟨hi.trans (mul_le_mul hp (b.reverse u hu) hn hh),
    hi.trans (mul_le_mul hp (tilt_bound u hu) hn hh)⟩

end BeyondBox.BilliardTable

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw

def geo (q : ℝ) (n : ℕ) := ((n : ℝ)+1)^2 * q^n

theorem geo_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 ≤ geo q n := by
  unfold geo
  positivity

theorem geo_sum {q : ℝ} (hq : 0 < q) (hu : q < 1) : Summable (geo q) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hq])
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_right q⁻¹
  refine ht.congr ?_
  intro n
  simp [geo, pow_succ, mul_assoc, hq.ne']

theorem decay_sum : Summable decay := by
  have hs := (summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3 / 2))
  unfold decay
  simpa using (summable_nat_add_iff 1).mpr hs

theorem decay_ratio (j r : ℕ) :
    decay j ≤ decay (j+r) * ((r:ℝ)+1)^2 := by
  have hp : 0 < (j:ℝ) + 1 := by positivity
  have hr : 0 < (r:ℝ) + 1 := by positivity
  have h : ((j:ℝ)+r+1) ^ (3 / 2 : ℝ) ≤ ((j:ℝ)+1) ^ (3 / 2 : ℝ) * ((r:ℝ)+1)^2 := by
    refine (rpow_le_rpow (by positivity)
      (show (j:ℝ)+r+1 ≤ ((j:ℝ)+1) * ((r:ℝ)+1) by nlinarith) (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
    rw [mul_rpow hp.le hr.le]
    exact mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (r:ℝ)+1)
        (by norm_num : (3/2:ℝ) ≤ 2)).trans_eq (by norm_num)) (by positivity)
  unfold decay
  rw [Nat.cast_add]
  field_simp
  linarith

theorem decay_short (j r : ℕ) (hr : r ≤ j) : decay j ≤ 4 * decay (j+r) := by
  have hp : 0 < (j:ℝ) + 1 := by positivity
  have hr' : (r:ℝ) ≤ j := by exact_mod_cast hr
  have h : ((j:ℝ)+r+1) ^ (3 / 2 : ℝ) ≤ 4 * ((j:ℝ)+1) ^ (3 / 2 : ℝ) := by
    refine (rpow_le_rpow (by positivity) (show (j:ℝ)+r+1 ≤ 2 * ((j:ℝ)+1) by linarith)
      (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
    rw [mul_rpow (by norm_num) hp.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3/2:ℝ) ≤ 2)).trans_eq (by norm_num)
  unfold decay
  rw [Nat.cast_add]
  field_simp
  linarith

theorem decay_pair (j r : ℕ) :
    decay j * decay r ≤ 4 * decay (j+r) * (decay j + decay r) := by
  have hp := decay_pos j
  have hq := decay_pos r
  have hd := decay_pos (j+r)
  rcases le_total r j with h|h
  · exact mul_le_mul (decay_short j r h) (le_add_of_nonneg_left hp.le) hq.le (by positivity)
  rw [mul_comm (decay j), add_comm j r]
  exact mul_le_mul (decay_short r j h) (le_add_of_nonneg_right hq.le)
    hp.le (by have := decay_pos (r+j); positivity)

def penalty (r h : ℕ) := exp (h / 200 - r / 4000 : ℝ)

def cost {m : ℕ} (n : Counts m) (j : ℕ) := visit n j + penalty (m-j) (height n j)

theorem penalty_pos (r h : ℕ) : 0 < penalty r h := exp_pos _

theorem cost_pos {m : ℕ} (n : Counts m) (j : ℕ) : 0 < cost n j :=
  add_pos (visit_pos _ _) (penalty_pos _ _)

def pitch (m j : ℕ) (A : ℝ) :=
  4 * A^2 * (decay j + decay (m-j)) * (∑' h, geo (1/2) h) +
  A * geo (exp (-1/8000)) (m-j) * ∑' h, geo (exp (-1/200)) h

def budget (A : ℝ) :=
  4 * A^2 * ((∑' j, decay j) + (∑' r, decay r)) * (∑' h, geo (1/2) h) +
  A * (∑' r, geo (exp (-1/8000)) r) * (∑' h, geo (exp (-1/200)) h)

theorem exp_geo {x : ℝ} (hx : x < 0) : Summable (geo (exp x)) :=
  geo_sum (exp_pos _) (by rwa [exp_lt_one_iff])

theorem rev_sum {f : ℕ → ℝ} (hf : Summable f) (hn : ∀ j, 0 ≤ f j) (m : ℕ) :
    ∑ j ∈ range (m+1), f (m-j) ≤ ∑' j, f j := by
  have hi : Set.InjOn (fun j => m-j) ↑(range (m+1)) := by
    intro j hj k hk h
    change m - j = m - k at h
    have := mem_range.mp hj
    have := mem_range.mp hk
    omega
  rw [← sum_image hi]
  exact hf.sum_le_tsum _ (fun j _ => hn j)

theorem pitch_sum {A : ℝ} (hA : 0 ≤ A) (m : ℕ) :
    ∑ j ∈ range (m+1), pitch m j A ≤ budget A := by
  unfold pitch budget
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum, sum_add_distrib]
  have h₁ : 0 ≤ ∑' h, geo (1/2) h := tsum_nonneg (geo_nonneg (by norm_num))
  have h₂ : 0 ≤ ∑' h, geo (exp (-1/200)) h := tsum_nonneg (geo_nonneg (exp_pos _).le)
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (decay_sum.sum_le_tsum _ fun i _ => (decay_pos i).le)
        (rev_sum decay_sum (fun i => (decay_pos i).le) m)) (by positivity)) h₁)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rev_sum (exp_geo (by norm_num)) (geo_nonneg (exp_pos _).le) m) hA) h₂)

end BeyondBox.BilliardTable
