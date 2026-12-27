module

public import BeyondBox.TwistDirections.BadPart
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Recovering the one-variable residue after splitting the good primes
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology

variable {P : Type*} {n : ℕ} {m : P → Fin n → ℕ} {w : P → ℝ}
  {bad : P → ℕ} {C s : ℝ}

theorem Factorization.diagonal (F : Factorization m w C) :
    Tendsto (fun s => s^n * ∑' p, term m w (fun _ => s) p) (𝓝[>] 0) (𝓝 C) := by
  have hB : Tendsto (fun s => F.B (fun _ => s)) (𝓝[>] 0) (𝓝 (F.B 0)) :=
    F.regular.tendsto.comp (tendsto_pi_nhds.mpr fun _ => tendsto_id.mono_left nhdsWithin_le_nhds)
  have hZ : Tendsto (fun s => ∏ i, s * F.z i s) (𝓝[>] 0)
      (𝓝 (∏ i, F.residue i)) := tendsto_finsetProd _ fun i _ => F.pole i
  rw [F.constant_eq]
  refine (hB.mul hZ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [(F.series _ (fun _ => hs)).tsum_eq, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin]
  ring

def withBad (m : P → Fin n → ℕ) (bad : P → ℕ) (w : P → ℝ) (s : ℝ) (p : P) :=
  term m w (fun _ => s) p * Real.exp (-s * Real.log (bad p))

private theorem bad_factor_bounds {x ν : ℝ} (hx : 1 ≤ x) (hs : 0 < s) (hν : 0 < ν) :
    1 - (s / ν) * x^ν ≤ Real.exp (-s * Real.log x) ∧ Real.exp (-s * Real.log x) ≤ 1 := by
  have hlog := Real.log_nonneg hx
  have hl : Real.log x ≤ x^ν / ν := by
    rw [le_div_iff₀ hν, Real.rpow_def_of_pos (by linarith : 0 < x)]
    linarith [Real.add_one_le_exp (Real.log x * ν)]
  refine ⟨?_, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hlog)⟩
  have hw : s * Real.log x ≤ (s/ν) * x^ν :=
    (mul_le_mul_of_nonneg_left hl hs.le).trans_eq (by ring)
  linarith [Real.add_one_le_exp (-s * Real.log x)]

theorem Weight.diagonal_bounds (F : Weight m bad w C)
    (hb : ∀ p, 0 < bad p) (hs : 0 < s) :
    Summable (withBad m bad w s) ∧
    (∑' p, term m w (fun _ => s) p) - (s / F.ν) *
        (∑' p, term m (tilt bad F.ν w) (fun _ => s) p) ≤ ∑' p, withBad m bad w s p ∧
    (∑' p, withBad m bad w s p) ≤ ∑' p, term m w (fun _ => s) p := by
  let f := term m w (fun _ => s)
  let g := term m (tilt bad F.ν w) (fun _ => s)
  have hf := (F.base.series _ (fun _ => hs)).summable
  have hg := (F.tilted.series _ (fun _ => hs)).summable
  have hf0 : ∀ p, 0 ≤ f p := fun p =>
    mul_nonneg (F.nonneg p) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hp (p : P) : 1 ≤ (bad p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (hb p)
  have h1 : withBad m bad w s ≤ f := fun p =>
    mul_le_of_le_one_right (hf0 p) (bad_factor_bounds (hp p) hs F.hν).2
  have h2 : (fun p => f p - (s/F.ν) * g p) ≤ withBad m bad w s := by
    intro p
    have he : g p = f p * (bad p : ℝ)^F.ν := by unfold g f term tilt; ring
    change f p - _ * g p ≤ f p * _
    rw [he]
    have h := mul_le_mul_of_nonneg_left (bad_factor_bounds (hp p) hs F.hν).1 (hf0 p)
    linarith
  have hw := Summable.of_nonneg_of_le
    (fun p => mul_nonneg (hf0 p) (Real.exp_pos _).le) h1 hf
  refine ⟨hw, ?_, hw.tsum_le_tsum h1 hf⟩
  rw [← tsum_mul_left, ← hf.tsum_sub (hg.mul_left _)]
  exact (hf.sub (hg.mul_left _)).tsum_le_tsum h2 hw

theorem Weight.withBad_limit (F : Weight m bad w C) (hb : ∀ p, 0 < bad p) :
    Tendsto (fun s => s^n * ∑' p, withBad m bad w s p) (𝓝[>] 0) (𝓝 C) := by
  have h0 : Tendsto (fun s => s / F.ν) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hh.div_const F.ν
  have hl := F.base.diagonal.sub (h0.mul F.tilted.diagonal)
  rw [zero_mul, sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl F.base.diagonal
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    have h := mul_le_mul_of_nonneg_left (F.diagonal_bounds hb hs).2.1 (pow_nonneg hs.le n)
    rw [mul_sub, mul_left_comm (s^n) (s/F.ν)] at h
    exact h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_le_mul_of_nonneg_left (F.diagonal_bounds hb hs).2.2 (pow_nonneg (le_of_lt hs) n)

def modulus (m : P → Fin n → ℕ) (bad : P → ℕ) (p : P) :=
  bad p * ∏ i, m p i

theorem withBad_eq (hm : ∀ p i, 0 < m p i) (hb : ∀ p, 0 < bad p) (p : P) :
    withBad m bad w s p = w p * Real.exp (-s * Real.log (modulus m bad p)) := by
  unfold withBad term modulus
  have hi : ∀ i, (m p i : ℝ) ≠ 0 := fun i => by exact_mod_cast (hm p i).ne'
  have hp : (bad p : ℝ) ≠ 0 := by exact_mod_cast (hb p).ne'
  rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul hp (prod_ne_zero_iff.mpr (fun i _ => hi i)),
    Real.log_prod (fun i _ => hi i), mul_add, mul_sum, Real.exp_add, Real.exp_sum]
  ring

/-- The exact constant of the directional count. The fiber identity records the
redistribution of each weight among the choices of good prime assignments. -/
theorem Weight.constant_limit (F : Weight m bad w C) (hm : ∀ p i, 0 < m p i)
    (hb : ∀ p, 0 < bad p) (σ : ℕ → ℝ)
    (hw : ∀ j : ℕ, (∑' p : modulus m bad ⁻¹' {j}, w p) = (j : ℝ) * σ j) :
    Tendsto (fun s : ℝ => s^n * ∑' j : ℕ, if j = 0 then 0 else (j : ℝ)^(1-s) * σ j)
      (𝓝[>] 0) (𝓝 C) := by
  refine (F.withBad_limit hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ht := (F.diagonal_bounds hb hs).1.hasSum.tsum_fiberwise (modulus m bad)
  rw [← ht.tsum_eq]
  congr 1
  apply tsum_congr
  intro j
  have he (p : modulus m bad ⁻¹' {j}) :
      withBad m bad w s p = w p * Real.exp (-s * Real.log j) := by
    rw [withBad_eq hm hb, show modulus m bad p = j from p.2]
  simp_rw [he]
  rw [tsum_mul_right, hw]
  by_cases hj : j = 0
  · simp [hj]
  · have hpos : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    rw [ite_eq_right hj, Real.rpow_def_of_pos hpos,
      show Real.log j * (1 - s) = Real.log j + -s * Real.log j by ring,
      Real.exp_add, Real.exp_log hpos]
    ring

end BeyondBox.TwistDirections
