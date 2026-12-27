module

public import BeyondBox.BilliardLaw.Bands
public import BeyondBox.BilliardLaw.Tolerances
public import BeyondBox.BilliardLaw.Geometric

/-!
# Weighted mass of the complete multiplication table
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

def charge (n : ℕ) : ℝ := 1 / √(n : ℝ)

theorem charge_nonneg (n : ℕ) : 0 ≤ charge n := by unfold charge; positivity

theorem sum_charge_le {U : ℝ} (hU : 0 < U) :
    ∑ n ∈ productTable U, charge n ≤
      ∑ a ∈ range (⌊U⌋₊+1), ∑ b ∈ range (⌊U⌋₊+1), ∑ n ∈ piece U a b, charge n := by
  let G := fun a b n => if n ∈ piece U a b then charge n else 0
  have hg (a b n : ℕ) : 0 ≤ G a b n := by
    unfold G
    split
    · exact charge_nonneg _
    · exact le_rfl
  let J := range (⌊U⌋₊+1)
  have hh (n : ℕ) (hn : n ∈ productTable U) : charge n ≤ ∑ a ∈ J, ∑ b ∈ J, G a b n := by
    obtain ⟨a,ha,b,hb,h⟩ := piece_cover hU hn
    refine le_trans ?_ (single_le_sum (f := fun x => ∑ y ∈ J, G x y n)
      (fun x _ => sum_nonneg fun y _ => hg x y n) ha)
    refine le_trans ?_ (single_le_sum (f := fun y => G a y n) (fun y _ => hg a y n) hb)
    simp [G,h]
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  unfold G
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun n hn => (mem_filter.mp hn).2)
    (fun n _ _ => charge_nonneg n)

private theorem sqrt_bands {U : ℝ} (hU : 0 < U) (a b : ℕ) :
    √(band U a * band U b) = U / 2 * decay ^ a * decay ^ b := by
  have h₁ : 0 < decay := decay_pos
  have h₂ : decay ^ 2 = 1 / 2 := by
    rw [decay, inv_pow, sq_sqrt (by norm_num), one_div]
  have he : (U / 2 * decay ^ a * decay ^ b) ^ 2 = band U a * band U b := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm a 2, mul_comm b 2,
      pow_mul, pow_mul, h₂]
    unfold band X
    rw [div_pow (1 : ℝ) 2 a, div_pow (1 : ℝ) 2 b, one_pow, one_pow]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [← he, sqrt_sq (by positivity)]

theorem piece_weight {C M : ℝ} {i : ℕ} (hC : 0 < C) (hM : 1 ≤ M) (hi : 2 ≤ i)
    (hc : ∀ a : ℕ, ∀ x : ℝ, band (M * √(X i)) a ^ 2 ≤ x →
      ((intervalDivisors x (band (M * √(X i)) a)).card : ℝ) ≤
        C * x * density i * (1 + (a : ℝ)) ^ 2)
    (a b : ℕ) :
    ∑ n ∈ piece (M * √(X i)) a b, charge n ≤
      2 * C * (M * √(X i)) * density i * ((1 + (a : ℝ)) ^ 2 * decay ^ a) * decay ^ b := by
  let U := M * √(X i)
  have hx := X_pos i
  have hm : 0 < M := by linarith
  have hU : 0 < U := by unfold U; positivity
  have ha := band_pos hU a
  have hb := band_pos hU b
  have hd := density_pos hi
  have hq := decay_pos
  by_cases hab : b ≤ a
  · have h₁ : band U a ^ 2 ≤ 4 * (band U a * band U b) := by
      nlinarith [mul_le_mul_of_nonneg_left (band_anti hU hab) ha.le]
    have h₂ := hc a _ h₁
    have h₃ := card_le_card (show piece U a b ⊆ intervalDivisors
      (4 * (band U a * band U b)) (band U a) from filter_subset _ _)
    let y := band U a * band U b
    have hy : 0 < y := mul_pos ha hb
    have h₄ : ∑ n ∈ piece U a b, charge n ≤ (piece U a b).card * (1 / √y) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun n hn => one_div_le_one_div_of_le (sqrt_pos_of_pos hy)
        (sqrt_le_sqrt (mem_filter.mp hn).2.2)
    refine h₄.trans ((mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h₃).trans h₂)
      (by positivity)).trans ?_)
    change C * (4 * y) * density i * (1 + (a : ℝ)) ^ 2 * (1 / √y) ≤
      2 * C * U * density i * ((1 + (a : ℝ)) ^ 2 * decay ^ a) * decay ^ b
    have he : √y = U / 2 * decay ^ a * decay ^ b := sqrt_bands hU a b
    have hsq := sq_sqrt hy.le
    rw [he] at hsq ⊢
    exact le_of_eq (by field_simp; linarith)
  · have hempty : piece U a b = ∅ := eq_empty_of_forall_notMem fun _ hn =>
      hab (mem_filter.mp hn).2.1
    change ∑ n ∈ piece U a b, charge n ≤ _
    rw [hempty, sum_empty]
    positivity

/-- The two factors are grouped independently. The resulting geometric
sums control the weighted mass needed for the convergent half. -/
theorem product_charge (hF : FordUpper) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ i : ℕ in atTop, ∀ M : ℝ, 1 ≤ M →
      (∑ n ∈ productTable (M * √(X i)), charge n) ≤ L * (M * √(X i)) * density i := by
  obtain ⟨C,hC,h⟩ := ford_bands hF
  let f := fun a : ℕ => (1 + (a : ℝ)) ^ 2 * decay ^ a
  have hf : Summable f := summable_geom_poly 2 decay_pos decay_lt
  have hq := decay_pos
  have hq' := sub_pos.mpr decay_lt
  have hp : 0 < ∑' a, f a := by
    refine lt_of_lt_of_le ?_ (hf.sum_le_tsum {0} (fun _ _ => by unfold f; positivity))
    simp [f]
  refine ⟨2 * C * (∑' a, f a) * (1 - decay)⁻¹, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with i h' hi
  intro M hM
  have hm : 0 < M := by linarith
  have hx := X_pos i
  have hd := density_pos hi
  let U := M * √(X i)
  let J := range (⌊U⌋₊ + 1)
  have hU : 0 < U := by unfold U; positivity
  refine (sum_charge_le hU).trans ((sum_le_sum fun a _ =>
    sum_le_sum fun b _ => piece_weight hC hM hi (h' M hM) a b).trans ?_)
  change ∑ a ∈ J, ∑ b ∈ J, 2 * C * U * density i * f a * decay ^ b ≤ _
  simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
  have hf' := hf.sum_le_tsum J (fun _ _ => by unfold f; positivity)
  have hg := (summable_geometric_of_lt_one hq.le decay_lt).sum_le_tsum J (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one hq.le decay_lt] at hg
  have hpos : 0 ≤ ∑ a ∈ J, f a := sum_nonneg fun _ _ => by unfold f; positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hf' (by positivity)) hg (by positivity)
    (by positivity)).trans ?_
  unfold U
  exact le_of_eq (by ring)

end BeyondBox.BilliardLaw
