module

public import BeyondBox.BilliardLaw.Crossings
public import BeyondBox.BilliardLaw.Squares
public import Mathlib.Data.Nat.Log

/-!
# The convergent half on all compact intervals
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory
open BeyondBox.DoublePell

theorem obstruction {ψ : ℕ → ℝ} (hψ : Gauge ψ) {α a b M : ℝ} (ha : 0 < a)
    (ha' : a ≤ α) (hb : α ≤ b) {i N : ℕ} (hi : 2 ^ i ≤ N)
    (he : ψ (2 ^ i) / X i < min a 1)
    {m n r s : ℕ} (hm : (m : ℝ) ≤ M * √(X i)) (hn : (n : ℝ) ≤ M * √(X i))
    (hr : (r : ℝ) ≤ M * √(X i)) (hs : (s : ℝ) ≤ M * √(X i)) (hne : (m,n) ≠ (r,s))
    (h : |level α m n - level α r s| ≤ ψ N / N) :
    α ∈ badScale ψ (2 * M) (b+1) i := by
  have hα := ha.trans_le ha'
  have hx := X_pos i
  have hi' : X i ≤ (N : ℝ) := by unfold X; exact_mod_cast hi
  have ht : ψ N / N ≤ ψ (2 ^ i) / X i :=
    (div_le_div_of_nonneg_right (hψ.anti (one_le_pow₀ (by norm_num)) hi)
      (Nat.cast_nonneg _)).trans (div_le_div_of_nonneg_left (hψ.dyadic_pos i).le hx hi')
  obtain ⟨u,hu,v,hv,hw⟩ := approximate hα ((lt_min_iff.mp he).1.trans_le ha')
    (lt_min_iff.mp he).2 hm hn hr hs hne (h.trans ht)
  have hu₀ : 1 ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u from product_pos hu)
  have hbound : (v : ℝ) ≤ (b+1) * u := by
    linarith [(abs_le.mp hw).1, (lt_min_iff.mp he).2,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) u)]
  unfold badScale bad
  rw [mul_assoc]
  exact Set.mem_iUnion₂.mpr ⟨u,hu, Set.mem_iUnion₂.mpr
    ⟨v,mem_filter.mpr ⟨hv,hbound⟩,(mem_strip (product_pos hu)).mpr hw⟩⟩

theorem log2_tendsto : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.2 fun B => (eventually_ge_atTop (2 ^ B)).mono
    fun _ h => Nat.le_log_of_pow_le (by norm_num) h

theorem small_gauge {ψ : ℕ → ℝ} (hψ : Gauge ψ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, ψ (2 ^ i) / X i < min a 1 := by
  have hu : 0 < min a 1 := lt_min ha zero_lt_one
  filter_upwards [X_tendsto.eventually_gt_atTop (ψ 1 / min a 1)] with i hi
  rw [div_lt_iff₀ (X_pos i)]
  exact (hψ.anti le_rfl (one_le_pow₀ (by norm_num))).trans_lt
    (by rw [div_lt_iff₀ hu] at hi; linarith)

theorem compact_convergence (hF : FordUpper) {ψ : ℕ → ℝ} (hψ : Gauge ψ)
    (hs : Summable (dyadicTerm ψ)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ α : ℝ, a ≤ α → α ≤ b → ∀ᶠ N : ℕ in atTop, ψ N / N < δ α N := by
  obtain ⟨C,hC,hbox⟩ := δ_attained (b := b) ha
  let M := max 1 (2 * C)
  have hM : 1 ≤ M := le_max_left _ _
  filter_upwards [ae_irrational,ae_bad_finite hF hψ hs (show 1 ≤ 2 * M by linarith)
    (show 0 < b + 1 by linarith)] with α hi he
  intro ha' hb'
  filter_upwards [eventually_ge_atTop 2, log2_tendsto.eventually he,
    log2_tendsto.eventually (small_gauge hψ ha)] with N hN hbad hsmall
  by_contra! h
  let i := Nat.log 2 N
  have hpow : 2 ^ i ≤ N := Nat.pow_log_le_self _ (by omega)
  have hu : N < 2 ^ (i+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hx := X_pos i
  have hu' : (N : ℝ) ≤ 2 * X i := by
    rw [mul_comm, X, ← pow_succ]
    exact_mod_cast hu.le
  have hroot : √(N : ℝ) ≤ 2 * √(X i) := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow,sq_sqrt hx.le]; linarith⟩
  have hbound : C * √(N : ℝ) ≤ M * √(X i) := by
    refine (mul_le_mul_of_nonneg_left hroot hC.le).trans ?_
    rw [← mul_assoc, mul_comm C]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)
  obtain ⟨m,n,r,s,_,_,_,_,hm,hn,hr,hs',hne,hδ⟩ := hbox ha' hb' hi hN
  exact hbad (obstruction hψ ha ha' hb' hpow hsmall (hm.trans hbound) (hn.trans hbound)
    (hr.trans hbound) (hs'.trans hbound) hne (hδ.symm.le.trans h))

theorem convergence_io (hF : FordUpper) {ψ : ℕ → ℝ} (hψ : Gauge ψ)
    (hs : Summable (dyadicTerm ψ)) :
    ∀ᵐ α : ℝ, 0 < α → ∀ᶠ N : ℕ in atTop, ψ N / N < δ α N := by
  have hc (k : ℕ) := compact_convergence hF hψ hs
    (by positivity : 0 < 1 / ((k : ℝ) + 1)) (by positivity : 0 < (k : ℝ) + 1)
  filter_upwards [ae_all_iff.mpr hc] with α h
  intro ha
  obtain ⟨k,hk⟩ := exists_nat_gt (max α (1 / α))
  have hp := (le_max_left _ _).trans_lt hk
  have hq := (le_max_right _ _).trans_lt hk
  refine h k ?_ (by linarith)
  rw [div_lt_iff₀ ha] at hq
  rw [div_le_iff₀ (by positivity)]
  linarith

end BeyondBox.BilliardLaw
