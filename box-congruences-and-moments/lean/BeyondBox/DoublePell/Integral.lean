module

public import BeyondBox.DoublePell.Embedding
public import BeyondBox.DoublePell.Cyclotomic

/-!
# Integral homogeneous factors in the quadratic order
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.DoublePell

variable {d n : ℕ} {R : ℝ} {u : ℤ√(d : ℤ)}

theorem sqrt_ge_one (hd : 0 < d) : 1 ≤ Real.sqrt d := by
  rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
  exact_mod_cast (show 1 ≤ d from hd)

theorem coords_le (hd : 0 < d) (hp : |posEmb u| ≤ R) (hm : |negEmb u| ≤ R) :
    |(u.re : ℝ)| ≤ R ∧ |(u.im : ℝ)| ≤ R := by
  have hr := (abs_add_le _ _).trans (add_le_add hp hm)
  have hi := (abs_sub _ _).trans (add_le_add hp hm)
  rw [emb_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hr
  rw [emb_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt d)] at hi
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right (sqrt_ge_one hd) (abs_nonneg (u.im : ℝ))]

/-- Homogenization uses only operations of the quadratic order. -/
def integralCyc (u : ℤ√(d : ℤ)) (n : ℕ) : ℤ√(d : ℤ) :=
  ∑ i ∈ (cyclotomic n ℤ).support, ((cyclotomic n ℤ).coeff i : ℤ√(d : ℤ)) *
    u^i * star u ^ (n.totient - i)

theorem integralCyc_map (f : ℤ√(d : ℤ) →+* ℝ) (hf : f (star u) ≠ 0) (n : ℕ) :
    f (integralCyc u n) = cyc (f u) (f (star u)) n := by
  rw [integralCyc,map_sum,cyc,← map_cyclotomic_int n ℝ,eval_map,
    eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ n.totient := by
    rw [← natDegree_cyclotomic n ℤ]
    exact le_natDegree_of_mem_supp i hi
  simp only [map_mul,map_intCast,map_pow,Int.coe_castRingHom,div_pow]
  have hp : f (star u) ^ n.totient = f (star u) ^ i * f (star u) ^ (n.totient - i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hp]
  field_simp

/-- The integral representative of a normalized homogeneous factor. -/
def factor (u : ℤ√(d : ℤ)) (n : ℕ) : ℤ :=
  if n = 1 then u.im else (integralCyc u n).re

theorem factor_eval (hy : negEmb u ≠ 0) (hxy : |negEmb u| < posEmb u)
    (hn : 0 < n) (hn' : n ≠ 1) :
    (factor u n : ℝ) = symCyc (posEmb u) (negEmb u) n := by
  have hx : posEmb u ≠ 0 := ((abs_nonneg _).trans_lt hxy).ne'
  have e := emb_add (integralCyc u n)
  rw [integralCyc_map posEmb (by rwa [posEmb_star]),
    integralCyc_map negEmb (by rwa [negEmb_star]),posEmb_star,negEmb_star] at e
  have hs := symCyc_swap hy hxy hn
  simp only [factor,symCyc,ite_eq_right hn'] at hs ⊢
  linarith

theorem factor_abs (hd : 0 < d) (hy : negEmb u ≠ 0) (hxy : |negEmb u| < posEmb u)
    (hn : 0 < n) :
    |(factor u n : ℝ)| ≤ (|posEmb u| + |negEmb u|)^n.totient := by
  by_cases h : n = 1
  · subst n
    simp only [factor,ite_true,Nat.totient_one,pow_one]
    exact (coords_le hd (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))).2
  rw [factor_eval hy hxy hn h,symCyc,ite_eq_right h]
  exact cyc_abs hy hn

theorem factor_prod (hd : 0 < d) (hy : negEmb u ≠ 0) (hxy : |negEmb u| < posEmb u)
    (hn : 0 < n) :
    ∏ i ∈ n.divisors, factor u i = (u^n).im := by
  let f := symCyc (posEmb u) (negEmb u)
  have h1 := Nat.one_mem_divisors.mpr hn.ne'
  have he : ∏ i ∈ n.divisors.erase 1, (factor u i : ℝ) =
      ∏ i ∈ n.divisors.erase 1, f i := by
    apply prod_congr rfl
    intro i hi
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    exact factor_eval hy hxy (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hm) hn) hne
  have hp : (∏ i ∈ n.divisors, f i) * (posEmb u - negEmb u) =
      posEmb u ^ n - negEmb u ^ n := symCyc_prod hy hn
  have hpow := emb_sub (u^n)
  rw [map_pow,map_pow] at hpow
  rw [← prod_erase_mul _ f h1, show f 1 = 1 by simp [f,symCyc], mul_one,
      ← he,emb_sub,hpow] at hp
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_prod,← prod_erase_mul _ _ h1,show factor u 1 = u.im by simp [factor]]
  apply mul_left_cancel₀ (show 2 * Real.sqrt d ≠ 0 by positivity)
  exact (by rw [← hp]; ring)

end BeyondBox.DoublePell
