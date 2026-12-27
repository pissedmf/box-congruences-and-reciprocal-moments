module

public import BeyondBox.UniformLittlewood.Kernel
public import BeyondBox.Thin.Harmonic
public import BeyondBox.Tail.Divisor

/-!
# C10. Absorbing the losses in the sieve bound into an arbitrarily small power
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

section Rows

open Real

def inputs (H : ℕ) (A : Finset ℕ) := Icc 1 H ×ˢ A

def prodIndex (u : ℕ × ℕ) : ℕ := u.1 * u.2

variable {N H : ℕ} {A : Finset ℕ} {B W X x y δ : ℝ}

theorem inputs_card (H : ℕ) (A : Finset ℕ) : (inputs H A).card = H * A.card := by
  simp [inputs,Nat.card_Icc]

theorem prodIndex_bounds (hA : ∀ a ∈ A, 0 < a ∧ (a:ℝ) ≤ X)
    {u : ℕ × ℕ} (hu : u ∈ inputs H A) :
    0 < prodIndex u ∧ (prodIndex u:ℝ) ≤ H * X := by
  obtain ⟨hh,ha⟩ := mem_product.mp hu
  obtain ⟨hl,hh⟩ := mem_Icc.mp hh
  obtain ⟨ha₀,haX⟩ := hA _ ha
  refine ⟨Nat.mul_pos hl ha₀,?_⟩
  rw [prodIndex,Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr hh) haX (by positivity) (by positivity)

theorem divisor_cost (hX : 1 ≤ X) (hH : (H:ℝ) ≤ X) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hA : ∀ a ∈ A, 0 < a ∧ (a:ℝ) ≤ X)
    {T : Finset (ℕ × ℕ)} (hT : T ⊆ inputs H A)
    (ht : ∀ u ∈ T, ∀ v ∈ T, prodIndex u = prodIndex v) :
    (T.card:ℝ) ≤ Pairs.Tail.cost δ * X^(2*δ) := by
  have hX' := zero_lt_one.trans_le hX
  have hc : 0 < Pairs.Tail.cost δ := Real.exp_pos _
  by_cases he : T.Nonempty
  · obtain ⟨u,hu⟩ := he
    obtain ⟨hm,hM⟩ := prodIndex_bounds hA (hT hu)
    have h' : T.card ≤ (prodIndex u).divisors.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro v hv
        apply Nat.mem_divisors.mpr
        refine ⟨?_,hm.ne'⟩
        rw [ht u hu v hv]
        exact dvd_mul_right _ _
      intro v hv w hw hEq
      have hp := ht v hv w hw
      change v.1 = w.1 at hEq
      have hv' := (mem_Icc.mp (mem_product.mp (hT hv)).1).1
      unfold prodIndex at hp
      rw [← hEq] at hp
      exact Prod.ext hEq (Nat.eq_of_mul_eq_mul_left hv' hp)
    refine (Nat.cast_le.mpr h').trans ((Pairs.Tail.pointwise hm hδ hδ').trans ?_)
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [mul_comm δ, ← Real.rpow_def_of_pos (by exact_mod_cast hm : (0:ℝ) < prodIndex u),
      Real.rpow_mul hX'.le, Real.rpow_two]
    exact Real.rpow_le_rpow (by positivity) (hM.trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hH hX'.le)) hδ.le
  · simp only [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    positivity

/-- A row of the Gram matrix is controlled after grouping by the block and phase bin. -/
theorem gram_row (hX : 1 ≤ X) (hH : (H:ℝ) ≤ X) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hA : ∀ a ∈ A, 0 < a ∧ (a:ℝ) ≤ X) (hB : 0 < B) (hW : 0 < W)
    (hN : (N:ℝ) ≤ 2*W)
    (hgap : ∀ k : ℕ, 0 < k → (k:ℝ) < B → 1/W ≤ ‖((k*x:ℝ):UnitAddCircle)‖) :
    ∑ u ∈ inputs H A, kernel N (prodIndex u*x - y) ≤
      ((⌊H*X/B⌋₊:ℝ)+1) * 2 * (Pairs.Tail.cost δ * X^(2*δ)) * (2*W) *
        (2 * log (1+((⌊W⌋₊+1:ℕ):ℝ))) := by
  let K := fun u => key B W x y (prodIndex u)
  let D := Pairs.Tail.cost δ * X^(2*δ)
  have hu : ∀ u ∈ inputs H A, K u ∈ keys B W (H*X) :=
    fun u h => key_mem hB hW (prodIndex_bounds hA h).2
  rw [← sum_fiberwise_of_maps_to hu]
  have hf (k : Key) (_ : k ∈ keys B W (H*X)) :
      ∑ u ∈ (inputs H A).filter (fun u => K u = k), kernel N (prodIndex u*x - y) ≤
        D * (2*W) * (1/(1+(k.2.2:ℝ))) := by
    let T := (inputs H A).filter (fun u => K u = k)
    have hm : (T.card:ℝ) ≤ D := by
      refine divisor_cost hX hH hδ hδ' hA (filter_subset _ _) ?_
      intro u h v h'
      exact key_unique hB hW hgap ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
    have ht (u : ℕ × ℕ) (h : u ∈ T) :
        kernel N (prodIndex u*x-y) ≤ (2*W) * (1/(1+(k.2.2:ℝ))) := by
      rw [← (mem_filter.mp h).2]
      exact kernel_bound hW hN _
    refine (sum_le_sum ht).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc D]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  refine (sum_le_sum hf).trans ?_
  simp only [keys,sum_product,← mul_sum,sum_const,card_range,card_univ,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_succ,Nat.cast_zero]
  have hd : 0 < D := by have h : 0 < Pairs.Tail.cost δ := exp_pos _; unfold D; positivity
  have hh := mul_le_mul_of_nonneg_left (Pairs.Thin.harmonic (⌊W⌋₊+1))
    (by positivity : 0 ≤ ((⌊H*X/B⌋₊:ℝ)+1) * 2 * D * (2*W))
  simp only [Nat.cast_succ] at hh
  unfold D at *
  linarith

end Rows

section RowCost

open Real

def rowConstant (c δ : ℝ) : ℝ := 16 * Pairs.Tail.cost δ * (1/c) * ((3/c)^δ / δ)

def exponent (τ ε : ℝ) := 1 - 1/(2*τ) + ε

variable {H : ℕ} {A : Finset ℕ} {τ c X x y δ ε : ℝ}

theorem rowConstant_pos (hc : 0 < c) (hδ : 0 < δ) : 0 < rowConstant c δ := by
  unfold rowConstant
  have h : 0 < Pairs.Tail.cost δ := exp_pos _
  positivity

theorem block_count (hX : 1 ≤ X) (hH : 1 ≤ H) (hτ : 1 ≤ τ) :
    (⌊H*X / X^(1/τ)⌋₊:ℝ)+1 ≤ 2*H*X^(1-1/τ) := by
  have hX' := zero_lt_one.trans_le hX
  have he : H*X / X^(1/τ) = H*X^(1-1/τ) := by
    rw [rpow_sub hX', rpow_one,mul_div_assoc]
  have hn : 1 ≤ (H:ℝ) * X^(1-1/τ) := by
    refine one_le_mul_of_one_le_of_one_le (by exact_mod_cast hH) (one_le_rpow hX ?_)
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hτ)
  rw [he]
  linarith [Nat.floor_le (by linarith : 0 ≤ (H:ℝ)*X^(1-1/τ))]

theorem harmonic_cost (hX : 1 ≤ X) (hc : 0 < c) (hc' : c ≤ 1) (hδ : 0 < δ) :
    log (1+((⌊X/c⌋₊+1:ℕ):ℝ)) ≤ (3/c)^δ / δ * X^δ := by
  have hX' := zero_lt_one.trans_le hX
  have hW : 1 ≤ X/c := (one_le_div hc).mpr (hc'.trans hX)
  have hb : 1+((⌊X/c⌋₊+1:ℕ):ℝ) ≤ 3/c*X := by
    push_cast
    rw [div_mul_eq_mul_div,mul_div_assoc]
    linarith [Nat.floor_le (by positivity : 0 ≤ X/c)]
  refine (log_le_log (by positivity) hb).trans ((Real.log_le_rpow_div
    (by positivity) hδ).trans_eq ?_)
  rw [mul_rpow (by positivity) hX'.le,div_mul_eq_mul_div]

theorem row_bound (hX : 1 ≤ X) (hH : (H:ℝ) ≤ X) (hH' : 1 ≤ H)
    (hτ : 1 ≤ τ) (hc : 0 < c) (hc' : c ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 3*δ ≤ 2*ε)
    (hA : ∀ a ∈ A, 0 < a ∧ (a:ℝ) ≤ X)
    (hx : ∀ k : ℕ, 0 < k → c/(k:ℝ)^τ ≤ ‖((k*x:ℝ):UnitAddCircle)‖) :
    ∑ u ∈ inputs H A, kernel (⌊X⌋₊+1) (prodIndex u*x-y) ≤
      rowConstant c δ * H * (X^exponent τ ε)^2 := by
  have hX' := zero_lt_one.trans_le hX
  have hW : X ≤ X/c := by rw [le_div_iff₀ hc]; exact mul_le_of_le_one_right hX'.le hc'
  have hN : ((⌊X⌋₊+1:ℕ):ℝ) ≤ 2*(X/c) := by push_cast; linarith [Nat.floor_le hX'.le]
  have hc₀ : 0 < Pairs.Tail.cost δ := exp_pos _
  have hτ' : 0 < τ := by linarith
  refine (gram_row hX hH hδ hδ' hA (by positivity) (hX'.trans_le hW) hN
    (finiteType_gap hX hτ hc hx)).trans ?_
  have ht : 1-1/τ+2*δ+1+δ ≤ exponent τ ε * (2:ℝ) := by
    unfold exponent
    rw [show 1/(2*τ) = 1/τ/2 by field_simp]
    linarith
  have hq : X^(1-1/τ+2*δ+1+δ) ≤ (X^exponent τ ε)^2 := by
    refine (rpow_le_rpow_of_exponent_le hX ht).trans_eq ?_
    rw [rpow_mul hX'.le,Real.rpow_two]
  rw [rpow_add hX',rpow_add hX',rpow_add hX',rpow_one] at hq
  have hh := harmonic_cost hX hc hc' hδ
  have hb := block_count hX hH' hτ
  calc
    _ ≤ (2*H*X^(1-1/τ)) * 2 * (Pairs.Tail.cost δ * X^(2*δ)) * (2*(X/c)) *
        (2 * ((3/c)^δ / δ * X^δ)) := by
      gcongr
      exact mul_nonneg (by norm_num) (log_nonneg (by simp; positivity))
    _ = rowConstant c δ * H * (X^(1-1/τ)*X^(2*δ)*X*X^δ) := by
      unfold rowConstant
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (rowConstant_pos hc hδ).le (Nat.cast_nonneg _))

end RowCost

end BeyondBox.UniformLittlewood
