module

public import BeyondBox.BilliardLaw.Balanced
public import BeyondBox.BilliardLaw.Geometric

/-!
# Upper bounds uniform in each factor band
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

theorem one_le_density {i : ℕ} (hi : 2 ≤ i) : 1 ≤ (i : ℝ) ^ 2 * density i := by
  have hi' : 1 < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
  have hi₀ : (0 : ℝ) < i := by linarith
  have hl := log_pos hi'
  have h₁ := rpow_le_rpow_of_exponent_le hi'.le (show -(1/2 : ℝ) ≤ -c by linarith [c_lt])
  have h₂ := rpow_le_rpow_of_nonpos hl (show log i ≤ (i : ℝ) by
    linarith [log_le_sub_one_of_pos hi₀]) (show -(3/2:ℝ) ≤ 0 by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg h₁ h₂ (by positivity) (by positivity)) (sq_nonneg (i : ℝ)))
  rw [← rpow_add hi₀, show -(1/2 : ℝ) + -(3/2:ℝ) = -((2:ℕ) : ℝ) by norm_num,
    rpow_neg hi₀.le, rpow_natCast, mul_inv_cancel₀ (by positivity)]

theorem interval_trivial {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    ((intervalDivisors x y).card : ℝ) ≤ x := by
  have hs : intervalDivisors x y ⊆ Icc 1 ⌊x⌋₊ := by
    intro n hn
    obtain ⟨hn',hp,_⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨hp,Nat.le_of_lt_succ (mem_range.mp hn')⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  simpa [Nat.card_Icc] using Nat.floor_le hx

/-- A factor band for a table of side length U, with dyadic index a. -/
def band (U : ℝ) (a : ℕ) := U / (2 * X a)

theorem band_pos {U : ℝ} (hU : 0 < U) (a : ℕ) : 0 < band U a :=
  div_pos hU (mul_pos (by norm_num) (X_pos a))

theorem band_anti {U : ℝ} (hU : 0 < U) : Antitone (band U) :=
  fun i _ h => div_le_div_of_nonneg_left hU.le (mul_pos (by norm_num) (X_pos i))
    (mul_le_mul_of_nonneg_left (X_mono h) (by norm_num))

private theorem band_lower {M : ℝ} (hM : 1 ≤ M) {i a : ℕ}
    (hl : log (band (M * √(X i)) a) < (i : ℝ) / 10) :
    (i : ℝ) ≤ 5 * (1 + a) := by
  have hm : 0 < M := by linarith
  have hi := X_pos i
  have ha := X_pos a
  rw [band, log_div (by positivity) (by positivity), log_mul hm.ne' (by positivity),
    log_sqrt hi.le, log_mul (by norm_num) ha.ne', X_log, X_log] at hl
  nlinarith [log_nonneg hM, log_two_gt_d9, log_two_lt_d9,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (show 0 ≤ log 2 - 3/5 by linarith [log_two_gt_d9]),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (show 0 ≤ 1 - log 2 by linarith [log_two_lt_d9])]

theorem ford_bands (hF : FordUpper) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, ∀ M : ℝ, 1 ≤ M → ∀ a : ℕ, ∀ x : ℝ,
      band (M * √(X i)) a ^ 2 ≤ x →
      ((intervalDivisors x (band (M * √(X i)) a)).card : ℝ) ≤
        C * x * density i * (1 + (a : ℝ)) ^ 2 := by
  obtain ⟨U,hU,hF⟩ := ford_uniform hF
  refine ⟨max U 25, by positivity, ?_⟩
  filter_upwards [hF, eventually_ge_atTop 2] with i hf hi
  intro M hM a x hx
  have hi' := X_pos i
  have hM' : 0 < M := by linarith
  have hy := band_pos (by positivity : 0 < M * √(X i)) a
  have hx' := lt_of_lt_of_le (sq_pos_of_pos hy) hx
  have hd := density_pos hi
  by_cases h : (i : ℝ) / 10 ≤ log (band (M * √(X i)) a)
  · refine (hf _ _ hy h hx).trans ?_
    exact (show U * x * density i ≤ max U 25 * x * density i by gcongr; exact le_max_left _ _).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  · have hi₁ := band_lower hM (lt_of_not_ge h)
    have hi₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hi₁ 2
    have h₀ : 1 ≤ 25 * density i * (1 + (a : ℝ)) ^ 2 := by
      have := (one_le_density hi).trans (mul_le_mul_of_nonneg_right hi₂ hd.le)
      linarith
    refine (interval_trivial hx'.le _).trans ?_
    have hC : 25 * density i * (1 + (a : ℝ)) ^ 2 ≤
        max U 25 * density i * (1 + (a : ℝ)) ^ 2 := by gcongr; exact le_max_right _ _
    exact (le_mul_of_one_le_left hx'.le (h₀.trans hC)).trans (le_of_eq (by ring))

def productTable (U : ℝ) : Finset ℕ :=
  ((Icc 1 ⌊U⌋₊) ×ˢ (Icc 1 ⌊U⌋₊)).image (fun p => p.1 * p.2)

theorem product_mem {U : ℝ} {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hu' : (u : ℝ) ≤ U) (hv' : (v : ℝ) ≤ U) : u * v ∈ productTable U :=
  mem_image.mpr ⟨(u,v),mem_product.mpr ⟨mem_Icc.mpr ⟨hu,Nat.le_floor hu'⟩,
    mem_Icc.mpr ⟨hv,Nat.le_floor hv'⟩⟩,rfl⟩

theorem product_pos {U : ℝ} {n : ℕ} (hn : n ∈ productTable U) : 0 < n := by
  obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hn
  obtain ⟨hu,hv⟩ := mem_product.mp hm
  exact Nat.mul_pos (mem_Icc.mp hu).1 (mem_Icc.mp hv).1

def piece (U : ℝ) (a b : ℕ) : Finset ℕ :=
  (intervalDivisors (4 * (band U a * band U b)) (band U a)).filter
    fun n => b ≤ a ∧ band U a * band U b ≤ n

theorem choose_band {U : ℝ} {u : ℕ} (hu : u ∈ Icc 1 ⌊U⌋₊) :
    ∃ a ∈ range (⌊U⌋₊ + 1), band U a < u ∧ (u : ℝ) ≤ 2 * band U a := by
  have hu' : 1 ≤ (u : ℝ) := by exact_mod_cast (mem_Icc.mp hu).1
  have hu₀ : 0 < (u : ℝ) := by linarith
  have hU₀ : 1 ≤ U := Nat.floor_pos.mp ((mem_Icc.mp hu).1.trans (mem_Icc.mp hu).2)
  have hU : (u : ℝ) ≤ U := (Nat.cast_le.mpr (mem_Icc.mp hu).2).trans
    (Nat.floor_le (by linarith))
  let r := U / u
  have hr : 1 ≤ r := (one_le_div hu₀).mpr hU
  have he : ∃ n : ℕ, r < X n := (X_tendsto.eventually_gt_atTop r).exists
  have ht := Nat.find_spec he
  cases h : Nat.find he with
  | zero =>
    rw [h, X, pow_zero] at ht
    linarith
  | succ a =>
    have hl : X a ≤ r := le_of_not_gt (Nat.find_min he (show a < Nat.find he by omega))
    rw [h, X_add, show X 1 = 2 by norm_num [X]] at ht
    have hlow := (le_div_iff₀ hu₀).mp hl
    have hhigh := (div_lt_iff₀ hu₀).mp ht
    have hX := X_pos a
    have ha : (a : ℝ) ≤ U := by
      linarith [one_add_le_scale a, le_mul_of_one_le_right hX.le hu']
    refine ⟨a, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ha)), ?_, ?_⟩
    · rw [band, div_lt_iff₀ (by positivity)]
      linarith
    · rw [band, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith

private theorem piece_mem {U : ℝ} {a b u v : ℕ} (hU : 0 < U) (hab : b ≤ a)
    (hu : band U a < u) (hu' : (u : ℝ) ≤ 2 * band U a)
    (hv : band U b < v) (hv' : (v : ℝ) ≤ 2 * band U b) :
    u * v ∈ piece U a b := by
  have ha := band_pos hU a
  have hb := band_pos hU b
  have hu₀ : 0 < u := by exact_mod_cast ha.trans hu
  have hv₀ : 0 < v := by exact_mod_cast hb.trans hv
  have hlow := mul_le_mul hu.le hv.le hb.le (Nat.cast_nonneg _)
  have hhigh := mul_le_mul hu' hv' (Nat.cast_nonneg _) (by positivity)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor ?_)),Nat.mul_pos hu₀ hv₀,u,dvd_mul_right _ _,hu,hu'⟩,
    hab,?_⟩
  · rw [Nat.cast_mul]
    linarith
  · rw [Nat.cast_mul]
    exact hlow

theorem piece_cover {U : ℝ} (hU : 0 < U) {n : ℕ} (hn : n ∈ productTable U) :
    ∃ a ∈ range (⌊U⌋₊ + 1), ∃ b ∈ range (⌊U⌋₊ + 1), n ∈ piece U a b := by
  obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hn
  obtain ⟨hu,hv⟩ := mem_product.mp hm
  obtain ⟨a,ha,h₁,h₂⟩ := choose_band hu
  obtain ⟨b,hb,h₃,h₄⟩ := choose_band hv
  rcases le_total b a with hab|hab
  · exact ⟨a,ha,b,hb,piece_mem hU hab h₁ h₂ h₃ h₄⟩
  · refine ⟨b,hb,a,ha,?_⟩
    change u * v ∈ piece U b a
    rw [mul_comm]
    exact piece_mem hU hab h₃ h₄ h₁ h₂

end BeyondBox.BilliardLaw
