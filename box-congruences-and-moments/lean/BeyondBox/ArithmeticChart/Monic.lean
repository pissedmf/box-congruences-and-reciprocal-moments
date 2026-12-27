module

public import BeyondBox.ArithmeticChart.Clearing
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Root heights after integral normalization
-/

@[expose] public section

noncomputable section

open Finset Polynomial Module
open scoped Classical

namespace BeyondBox.ArithmeticChart

open scoped NNReal

variable {L : Type*} [Field L] [Algebra ℚ L] {M n b d : ℕ} {P : L[X]} {z : L}

/-- Cauchy's inequality for the conjugates, with one extra power of M. -/
theorem root_of_monic (hM : 2 ≤ M) (hp : P.Monic) (hd : 0 < P.natDegree)
    (hc : ∀ j, Limited M b (P.coeff j)) (hz : P.eval z = 0) :
    Limited M (b+1) z := by
  have he : IsIntegral ℤ (P.eval z) := by rw [hz]; exact isIntegral_zero
  refine ⟨IsIntegral.of_aeval_monic_of_isIntegral_coeff hp hd.ne' he (fun i => (hc i).integral),
    fun τ => ?_⟩
  let Q := P.map τ.toRingHom
  have hm : Q.Monic := hp.map _
  have hu : Q.IsRoot (τ z) := by
    rw [IsRoot.def,show Q = P.map τ.toRingHom from rfl,← Polynomial.eval₂_eq_eval_map]
    change P.eval₂ τ.toRingHom (τ.toRingHom z) = 0
    rw [Polynomial.eval₂_at_apply,hz,map_zero]
  have hb : ‖τ z‖₊ ≤ (M:ℝ≥0)^b+1 := by
    apply (hu.norm_lt_cauchyBound hm.ne_zero).le.trans
    rw [cauchyBound,hm.leadingCoeff,nnNorm_one,div_one]
    refine add_le_add_left (Finset.sup_le fun i _ => ?_) _
    rw [show Q = P.map τ.toRingHom from rfl,coeff_map]
    exact_mod_cast (hc i).size τ
  have h : ‖τ z‖ ≤ (M:ℝ)^b+1 := by exact_mod_cast hb
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast hM
  rw [pow_succ]
  refine h.trans ((add_le_add le_rfl (one_le_pow₀ (n := b) (show (1:ℝ) ≤ M by linarith))).trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hM' (by positivity)

theorem scaled_root (hM : 2 ≤ M) (hp : 0 < P.natDegree) (hd : P.natDegree ≤ d)
    (hc : ∀ j, Limited M b (P.coeff j)) (hz : P.eval z = 0) :
    Limited M (b+b*d+1) (P.leadingCoeff*z) := by
  have hn : P ≠ 0 := by rintro rfl; simp at hp
  have he : P.integralNormalization.eval (P.leadingCoeff*z) = 0 := by
    have hq : P.eval₂ (RingHom.id L) z = 0 := hz
    exact integralNormalization_eval₂_eq_zero (RingHom.id L) hq (fun _ h => h)
  apply root_of_monic hM (monic_integralNormalization hn) (by rwa [natDegree_integralNormalization])
    _ he
  intro i
  rw [integralNormalization_coeff]
  split
  · simpa using (Limited.nat (L := L) (M := M) (b := b+b*d) (a := 1)
      (one_le_pow₀ (show 1 ≤ M by omega)))
  · have hl : Limited M b P.leadingCoeff := hc _
    exact (hc i).mul ((hl.pow _).mono hM (Nat.mul_le_mul_left _ (by omega)))

def rootExp (n b d : ℕ) := reciprocalExp n b + (b+b*d+1)

/-- Produce a positive integer denominator. The same exponent bounds the
denominator and every conjugate after clearing it. -/
theorem root_bound [FiniteDimensional ℚ L] (hM : 2 ≤ M) (hn : finrank ℚ L ≤ n)
    (hp : 0 < P.natDegree) (hd : P.natDegree ≤ d) (hc : ∀ j, Limited M b (P.coeff j))
    (hz : P.eval z = 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ M^rootExp n b d ∧ Limited M (rootExp n b d) ((D:L)*z) := by
  have hl : Limited M b P.leadingCoeff := hc _
  have he : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hp)
  obtain ⟨D,hD,hb,t,ht,ht'⟩ := hl.inverse hM hn he
  refine ⟨D,hD,hb.trans (pow_le_pow_right₀ (by omega) ?_),?_⟩
  · unfold rootExp reciprocalExp
    omega
  · rw [ht',mul_assoc]
    exact ht.mul (scaled_root hM hp hd hc hz)

end BeyondBox.ArithmeticChart
