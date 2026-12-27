module

public import BeyondBox.PellGaps.Cyclo
public import BeyondBox.PellGaps.Triangle

/-!
# Möbius inversion of the logarithmic ratios of Pell factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Orbit
variable (P : Orbit)

def z (h : ℕ) : ℝ := ((P.E ^ h)⁻¹)^2

theorem z_pos (h : ℕ) : 0 < P.z h := sq_pos_of_pos (inv_pos.mpr (pow_pos P.E_pos _))

theorem z_le {h : ℕ} (hh : 0 < h) : P.z h ≤ 1 / 2 := by
  have hb : 2 ≤ P.E ^ h := P.two_lt_E.le.trans (le_self_pow₀ P.one_lt_E.le hh.ne')
  have hi : (P.E ^ h)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hb
  unfold z
  nlinarith [inv_pos.mpr (pow_pos P.E_pos h)]

theorem kernel_eq {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    kernel (P.z h) n = log P.s + (log (P.Y (h*n)) - log (P.X (h*n))) := by
  have he := pow_pos P.E_pos (h*n)
  have hx := Int.cast_pos (R := ℝ) |>.mpr (P.X_pos (h*n))
  have hy := Int.cast_pos (R := ℝ) |>.mpr (P.Y_pos (mul_pos hh hn))
  have hs := P.s_pos
  have hz : P.z h ^ n * P.E ^ (h*n) = (P.E ^ (h*n))⁻¹ := by
    unfold z
    rw [← pow_mul, mul_comm 2 n, pow_mul, inv_pow, ← pow_mul]
    field_simp
  have h₁ : (1 - P.z h ^ n) * P.E ^ (h*n) = 2 * P.s * P.Y (h*n) := by
    rw [sub_mul, one_mul, hz, P.inverse, P.power]
    ring
  have h₂ : (1 + P.z h ^ n) * P.E ^ (h*n) = 2 * P.X (h*n) := by
    rw [add_mul, one_mul, hz, P.inverse, P.power]
    ring
  have hm : 1 - P.z h ^ n ≠ 0 := by
    intro hv
    rw [hv, zero_mul] at h₁
    exact (by positivity : 0 < 2 * P.s * P.Y (h*n)).ne h₁
  have hpp : 0 < 1 + P.z h ^ n := by have := P.z_pos h; positivity
  have hl := congrArg log h₁
  have hr := congrArg log h₂
  rw [log_mul hm he.ne', log_mul (by positivity) hy.ne', log_mul (by norm_num) hs.ne'] at hl
  rw [log_mul hpp.ne' he.ne', log_mul (by norm_num) hx.ne'] at hr
  unfold kernel
  linarith

def tilt (h d : ℕ) : ℝ := (if d = 1 then log P.s else 0) +
  (log (P.factor false h d) - log (P.factor true h d))

theorem sum_factor_log (plus : Bool) {h n : ℕ} (hh : 0 < h) (hn : Odd n) :
    ∑ d ∈ n.divisors, log (P.factor plus h d) = log (P.coord plus (h*n)) := by
  rw [← P.factor_product plus hh hn, Int.cast_prod, log_prod]
  intro d hd
  exact (Int.cast_pos.mpr (P.factor_pos plus hh (hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)))).ne'

theorem sum_tilt {h n : ℕ} (hh : 0 < h) (hn : Odd n) :
    ∑ d ∈ n.divisors, P.tilt h d = kernel (P.z h) n := by
  rw [P.kernel_eq hh hn.pos]
  unfold tilt
  rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq_of_mem' _ _ _
    (Nat.one_mem_divisors.mpr hn.pos.ne'), P.sum_factor_log _ hh hn, P.sum_factor_log _ hh hn]
  rfl

theorem tilt_eq {h L : ℕ} (hh : 0 < h) (hL : Odd L) (d : ℕ) (hd : d ∈ L.divisors) :
    P.tilt h d = ∑ e ∈ L.divisors, (entry d e : ℝ) * kernel (P.z h) e := by
  have hs : ∀ a b : ℕ, a ∣ b → b ∈ {j : ℕ | j ∣ L} → a ∈ {j : ℕ | j ∣ L} :=
    fun _ _ h₁ h₂ ↦ h₁.trans h₂
  have hpos := Nat.pos_of_mem_divisors hd
  have hdv := Nat.dvd_of_mem_divisors hd
  have ht := (sum_eq_iff_sum_mul_moebius_eq_on (f := P.tilt h) (g := kernel (P.z h))
    {j : ℕ | j ∣ L} hs).mp (fun _ _ hj ↦ P.sum_tilt hh (hL.of_dvd_nat hj)) d hpos hdv
  rw [Nat.sum_divisorsAntidiagonal' (f := fun i j ↦ (μ i : ℝ) * kernel (P.z h) j)] at ht
  rw [← ht]
  have hsub : d.divisors ⊆ L.divisors := fun e he ↦ Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors he).trans hdv,hL.pos.ne'⟩
  refine Eq.trans (b := ∑ e ∈ d.divisors, (entry d e : ℝ) * kernel (P.z h) e) ?_ ?_
  · exact sum_congr rfl fun e he ↦ by rw [entry, ite_eq_left (Nat.dvd_of_mem_divisors he)]
  · refine sum_subset hsub fun e _ he ↦ ?_
    have hne : ¬ e ∣ d := fun hv ↦ he (Nat.mem_divisors.mpr ⟨hv,hpos.ne'⟩)
    simp [entry,hne]

end Orbit
end BeyondBox.PellGaps
