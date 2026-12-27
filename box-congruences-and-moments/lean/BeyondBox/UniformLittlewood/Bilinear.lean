module

public import BeyondBox.UniformLittlewood.Kernel
public import BeyondBox.UniformLittlewood.RowCost

/-!
# C10. The frequency average for all pair products of a finite set
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

section Gram

open scoped ComplexConjugate

variable {ι : Type*} {N : ℕ} {A : Finset ℕ} {T : Finset ι} {freq : ι → ℝ} {u : ι → ℂ}

def trig (T : Finset ι) (freq : ι → ℝ) (u : ι → ℂ) (a : ℕ) :=
  ∑ i ∈ T, u i * phase (a * freq i)

theorem trig_expand (a : ℕ) :
    ‖trig T freq u a‖^2 = ∑ j ∈ T, ∑ i ∈ T,
      (u i * conj (u j) * phase (a * (freq i - freq j))).re := by
  rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,trig]
  rw [map_sum,mul_sum]
  simp only [sum_mul,Complex.re_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [map_mul,mul_sub,phase_sub]
  congr 1
  ring

theorem gram_square (hu : ∀ i ∈ T, ‖u i‖ ≤ 1) :
    ∑ a ∈ range N, ‖trig T freq u a‖^2 ≤
      ∑ j ∈ T, ∑ i ∈ T, kernel N (freq i - freq j) := by
  simp only [trig_expand]
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [← Complex.re_sum, ← mul_sum]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj]
  unfold kernel
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hu i hi)).trans (hu j hj))

theorem trig_bound {R : ℝ} (hu : ∀ i ∈ T, ‖u i‖ ≤ 1)
    (hA : A ⊆ range N) (hrow : ∀ y : ℝ, ∑ i ∈ T, kernel N (freq i - y) ≤ R) :
    ‖∑ a ∈ A, trig T freq u a‖^2 ≤ (A.card:ℝ) * (T.card * R) := by
  have hs : ∑ a ∈ A, ‖trig T freq u a‖^2 ≤ T.card * R := by
    refine (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)).trans
      ((gram_square hu).trans ?_)
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ _ => hrow _
  have hc := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ))
    (fun a => ‖trig T freq u a‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A _) _).trans
    (hc.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)))

/-- The rotation making a Fourier coefficient nonnegative. -/
def straighten (z : ℂ) := conj z / (‖z‖:ℂ)

theorem straighten_norm (z : ℂ) : ‖straighten z‖ ≤ 1 := by
  rw [straighten,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z)]
  by_cases h : z = 0
  · simp [h]
  · rw [div_self (norm_ne_zero_iff.mpr h)]

theorem straighten_mul (z : ℂ) : straighten z * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  · rw [straighten, div_mul_eq_mul_div, mul_comm (conj z),Complex.mul_conj,
      ← Complex.sq_norm, Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (by exact_mod_cast
        (norm_ne_zero_iff.mpr h))]

end Gram

section Bilinear

open Real

def productPhase (x γ : ℝ) (v : ℕ × ℕ) := (v.1:ℝ) * v.2 * x - γ

def fourierSum (A : Finset ℕ) (x γ : ℝ) (h : ℕ) :=
  ∑ v ∈ A ×ˢ A, phase (h * productPhase x γ v)

def coeff (A : Finset ℕ) (x γ : ℝ) (u : ℕ × ℕ) :=
  straighten (fourierSum A x γ u.1) * phase (-(u.1 * γ))

def costSum (A : Finset ℕ) (x γ : ℝ) (H : ℕ) : ℝ :=
  ∑ h ∈ Icc 1 H, ‖fourierSum A x γ h‖

variable {H : ℕ} {A : Finset ℕ} {τ c X x γ δ ε : ℝ}

theorem coeff_norm (A : Finset ℕ) (x γ : ℝ) (u : ℕ × ℕ) : ‖coeff A x γ u‖ ≤ 1 := by
  rw [coeff,norm_mul,phase_norm,mul_one]
  exact straighten_norm _

theorem costSum_eq (A : Finset ℕ) (x γ : ℝ) (H : ℕ) :
    costSum A x γ H =
      ‖∑ a ∈ A, trig (inputs H A) (fun u => prodIndex u*x) (coeff A x γ) a‖ := by
  have he : (costSum A x γ H:ℂ) =
      ∑ a ∈ A, trig (inputs H A) (fun u => prodIndex u*x) (coeff A x γ) a := by
    unfold costSum trig inputs
    rw [Complex.ofReal_sum]
    have expand (h : ℕ) : (‖fourierSum A x γ h‖:ℂ) =
        ∑ a ∈ A, ∑ b ∈ A,
          straighten (fourierSum A x γ h) * phase (h * productPhase x γ (a,b)) := by
      rw [← straighten_mul]
      conv => lhs; rhs; rw [fourierSum,sum_product]
      simp only [mul_sum]
    simp only [expand,sum_product]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun h _ => sum_congr rfl fun b _ => ?_
    simp only [coeff,productPhase,prodIndex,Nat.cast_mul]
    rw [mul_assoc (straighten _) (phase _) (phase _),← phase_add]
    congr 2
    ring
  rw [← he, Complex.norm_real,Real.norm_of_nonneg]
  exact sum_nonneg fun _ _ => norm_nonneg _

def averageConstant (c δ : ℝ) := rowConstant c δ + 1

theorem average_bound (hX : 1 ≤ X) (hH : (H:ℝ) ≤ X) (hH' : 1 ≤ H)
    (hτ : 1 ≤ τ) (hc : 0 < c) (hc' : c ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 3*δ ≤ 2*ε)
    (hA : ∀ a ∈ A, 0 < a ∧ (a:ℝ) ≤ X)
    (hx : ∀ k : ℕ, 0 < k → c/(k:ℝ)^τ ≤ ‖((k*x:ℝ):UnitAddCircle)‖) :
    costSum A x γ H ≤ averageConstant c δ * H * A.card * X^exponent τ ε := by
  have hs : A ⊆ range (⌊X⌋₊+1) := fun a ha =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hA a ha).2))
  have hh := trig_bound (T := inputs H A) (freq := fun u => prodIndex u*x)
    (u := coeff A x γ) (fun u _ => coeff_norm _ _ _ u) hs
    (fun _ => row_bound hX hH hH' hτ hc hc' hδ hδ' he hA hx)
  rw [← costSum_eq,inputs_card,Nat.cast_mul] at hh
  have hr := rowConstant_pos hc hδ
  have ha : 0 < averageConstant c δ := by unfold averageConstant; linarith
  apply le_of_sq_le_sq _ (by positivity)
  refine hh.trans ?_
  have hh' : rowConstant c δ ≤ (averageConstant c δ)^2 := by
    unfold averageConstant
    nlinarith [sq_nonneg (rowConstant c δ)]
  have hh'' := mul_le_mul_of_nonneg_right hh'
    (by positivity : 0 ≤ ((H:ℝ)*A.card*X^exponent τ ε)^2)
  linarith

end Bilinear

end BeyondBox.UniformLittlewood
