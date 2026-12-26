module

public import BeyondBox.Pairs.Box

/-!
# The exact Fourier transform of independent binary divisor choices
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

namespace BeyondBox.Pairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Real

def wave (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

@[simp] theorem abs_wave (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_add (x y) : wave (x+y) = wave x * wave y := by
  rw [wave,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

theorem wave_neg (x) : (starRingEnd ℂ) (wave x) = wave (-x) := by
  simp [wave,← Complex.exp_conj]

theorem wave_sum {α : Type*} (s : Finset α) (x : α → ℝ) :
    wave (∑ i ∈ s, x i) = ∏ i ∈ s, wave (x i) := by
  simp only [wave,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem binary (x : ℝ) : wave x + wave (-x) = 2 * (Real.cos x : ℂ) := by
  rw [Complex.ofReal_cos,Complex.cos,wave,wave,Complex.ofReal_neg]; ring

theorem sign_identity (t : ι → ℝ) (x : ℝ) :
    ∑ s : Finset ι, wave (phase t s * x) =
      (2:ℂ)^Fintype.card ι * (↑(∏ i, cos (t i*x)) : ℂ) := by
  have he (s : Finset ι) : wave (phase t s * x) =
      (∏ i ∈ s, wave (t i * x)) * ∏ i ∈ univ \ s, wave (-(t i*x)) := by
    rw [phase,sum_mul,wave_sum]
    have hh (i) : wave (sign s i * t i * x) =
        if i ∈ s then wave (t i*x) else wave (-(t i*x)) := by
      by_cases hi : i ∈ s <;> simp [sign,hi]
    simp only [hh,prod_ite,filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff]
  simp_rw [he]
  rw [← powerset_univ,← prod_add (fun i => wave (t i*x)) (fun i => wave (-(t i*x)))]
  simp only [binary,prod_mul_distrib,prod_const,card_univ,Complex.ofReal_prod]

theorem cosine_average (t : ι → ℝ) (x : ℝ) :
    ∑ s : Finset ι, cos (phase t s*x) =
      (2:ℝ)^Fintype.card ι * ∏ i, cos (t i*x) := by
  have he := congrArg Complex.re (sign_identity t x)
  rw [Complex.re_sum,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re] at he
  simpa only [wave,Complex.exp_ofReal_mul_I_re] using he

end BeyondBox.Pairs
