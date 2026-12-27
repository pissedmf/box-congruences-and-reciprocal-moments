module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.NormNum

/-!
# Common multiplicative refinements and the divisor square moment
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι : Type*}

private theorem split_factor (y : ι → ℕ) (S : Finset ι) {d : ℕ}
    (hd : d ∣ ∏ i ∈ S, y i) :
    ∃ f : ι → ℕ, ∏ i ∈ S, f i = d ∧ ∀ i ∈ S, f i ∣ y i := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    simp only [prod_empty, Nat.dvd_one] at hd
    exact ⟨fun _ => 1, by simp [hd]⟩
  | @insert a S ha ih =>
    rw [prod_insert ha] at hd
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨f, hf, hf'⟩ := ih hv
    refine ⟨fun i => if i = a then u else f i, ?_, ?_⟩
    · rw [prod_insert ha, ite_eq_left rfl, ← hf]
      exact congrArg (u * ·) (prod_congr rfl fun i hi =>
        ite_eq_right (show i ≠ a by rintro rfl; contradiction))
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using hu
      · simp only [ite_eq_right (show i ≠ a by rintro rfl; contradiction)]
        exact hf' i hi

private theorem refine_rows [Fintype ι] (x : ι → ℕ) (S : Finset ι)
    (hx : ∀ i, 0 < x i) (y : ι → ℕ) (h : ∏ i ∈ S, x i = ∏ j, y j) :
    ∃ m : ι → ι → ℕ, (∀ i ∈ S, ∏ j, m i j = x i) ∧
      ∀ j, ∏ i ∈ S, m i j = y j := by
  induction S using Finset.induction_on generalizing y with
  | empty =>
    refine ⟨fun _ _ => 1, by simp, fun j => ?_⟩
    rw [prod_empty]
    exact (Nat.eq_one_of_dvd_one (by rw [← prod_empty (f := x), h]; exact dvd_prod_of_mem y (mem_univ j))).symm
  | @insert a S ha ih =>
    rw [prod_insert ha] at h
    obtain ⟨f, hf, hf'⟩ := split_factor y univ (d := x a) (by rw [← h]; exact dvd_mul_right _ _)
    have hd (j : ι) := hf' j (mem_univ j)
    let t (j : ι) := y j / f j
    have ht (j : ι) : f j * t j = y j := Nat.mul_div_cancel' (hd j)
    have he : ∏ i ∈ S, x i = ∏ j, t j := by
      apply Nat.eq_of_mul_eq_mul_left (hx a)
      rw [h, ← hf, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => (ht j).symm
    obtain ⟨m, hm, hm'⟩ := ih t he
    refine ⟨fun i => if i = a then f else m i, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using hf
      · simp only [ite_eq_right (show i ≠ a by rintro rfl; contradiction)]
        exact hm i hi
    · intro j
      simp only [prod_insert ha]
      rw [← ht, ← hm']
      exact congrArg (f j * ·) (prod_congr rfl fun i hi => by
        simp only [ite_eq_right (show i ≠ a by rintro rfl; contradiction)])

/-- A common refinement proves the square-divisor inequality without
choosing a matching of prime exponents. -/
theorem common_refinement [Fintype ι] {x y : ι → ℕ}
    (hx : ∀ i, 0 < x i) (h : ∏ i, x i = ∏ j, y j) :
    ∃ m : ι × ι → ℕ, (∀ i, ∏ j, m (i, j) = x i) ∧
      (∀ j, ∏ i, m (i, j) = y j) ∧ ∏ a, m a = ∏ i, x i := by
  obtain ⟨m, hm, hm'⟩ := refine_rows x univ hx y h
  refine ⟨fun a => m a.1 a.2, fun i => hm i (mem_univ i), hm', ?_⟩
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl hm

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

variable {ι : Type*} [Fintype ι]

/-- Positive ordered tuples with product n. -/
def factorizations (ι : Type*) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Icc 1 n).filter fun x => ∏ i, x i = n

theorem mem_factorizations {n : ℕ} {x : ι → ℕ} (hn : 0 < n) :
    x ∈ factorizations ι n ↔ ∏ i, x i = n := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
  have hd : x i ∣ n := by rw [← h]; exact dvd_prod_of_mem x (mem_univ i)
  exact ⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩

theorem count_square {n : ℕ} (hn : 0 < n) :
    (factorizations ι n).card ^ 2 ≤ (factorizations (ι × ι) n).card := by
  let v := factorizations ι n
  let project (m : ι × ι → ℕ) := ((fun i => ∏ j, m (i,j)), fun j => ∏ i, m (i,j))
  have hs : v ×ˢ v ⊆ (factorizations (ι × ι) n).image project := by
    rintro ⟨x,y⟩ h
    have hx := (mem_factorizations hn).mp (mem_product.mp h).1
    have hy := (mem_factorizations hn).mp (mem_product.mp h).2
    have hp : ∀ i, 0 < x i := fun i => Nat.pos_of_dvd_of_pos
      (by rw [← hx]; exact dvd_prod_of_mem x (mem_univ i)) hn
    obtain ⟨m, hm, hm', hp'⟩ := common_refinement hp (hx.trans hy.symm)
    exact mem_image.mpr ⟨m, (mem_factorizations hn).mpr (hp'.trans hx),
      Prod.ext (funext hm) (funext hm')⟩
  rw [sq, ← card_product]
  exact (card_le_card hs).trans card_image_le

theorem reciprocal_box (ι : Type*) [Fintype ι] (X : ℕ) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Icc 1 X), (↑(∏ i, x i) : ℝ)⁻¹ ≤
      (1 + Real.log X) ^ Fintype.card ι := by
  have h : ∑ n ∈ Icc 1 X, (n : ℝ)⁻¹ ≤ 1 + Real.log X := by
    simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log X
  simp only [Nat.cast_prod, ← prod_inv_distrib]
  rw [← prod_univ_sum (fun _ : ι => Icc 1 X) (fun _ n => (n : ℝ)⁻¹)]
  simp only [prod_const, card_univ]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) h _

/-- A scaled count. The exponent t (instead of t-1) allows the same argument
for every finite index type, including an empty family of factors. -/
theorem count_hyperbola (ι : Type*) [Fintype ι] {H : Finset ℕ}
    {X m : ℕ} (hH : ∀ n ∈ H, 0 < n) (hm : 0 < m)
    (hX : ∀ n ∈ H, m * n ≤ X) :
    (∑ n ∈ H, ((factorizations ι n).card : ℝ)) ≤
      (X : ℝ) * (1 + Real.log X) ^ Fintype.card ι / m := by
  let T := H.biUnion (factorizations ι)
  let B := Fintype.piFinset (fun _ : ι => Icc 1 X)
  have hd : (H : Set ℕ).PairwiseDisjoint (factorizations ι) := by
    intro a ha b hb hne
    exact disjoint_left.mpr fun _ h₁ h₂ =>
      hne (((mem_factorizations (hH a ha)).mp h₁).symm.trans ((mem_factorizations (hH b hb)).mp h₂))
  have hs : T ⊆ B := by
    intro x hx
    obtain ⟨n, hn, hx'⟩ := mem_biUnion.mp hx
    have hu : n ≤ X := (Nat.le_mul_of_pos_left n hm).trans (hX n hn)
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx').1 i)
    exact mem_Icc.mpr ⟨hi.1, hi.2.trans hu⟩
  rw [le_div_iff₀ (by exact_mod_cast hm : (0:ℝ) < m), ← Nat.cast_sum,
    ← card_biUnion hd, ← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ ∑ x ∈ T, (X : ℝ) * (↑(∏ i, x i) : ℝ)⁻¹ := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨n, hn, hx'⟩ := mem_biUnion.mp hx
      rw [(mem_factorizations (hH n hn)).mp hx', ← div_eq_mul_inv,
        le_div_iff₀ (by exact_mod_cast hH n hn : (0:ℝ) < n)]
      exact_mod_cast hX n hn
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
        by positivity)).trans (reciprocal_box ι X)) (by positivity)

end BeyondBox.MarkedComparison
