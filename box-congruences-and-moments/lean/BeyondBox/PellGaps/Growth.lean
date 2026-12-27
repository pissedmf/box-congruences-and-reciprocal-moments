module

public import BeyondBox.PellGaps.Block
public import BeyondBox.PellGaps.Primes

/-!
# Uniform logarithmic control and size of each stage
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real Filter
open scoped Topology

theorem Orbit.tail_bound (P : Orbit) {b : ℕ} (hb : 0 < b) (x : ℕ) :
    8 * ((primeProduct x).divisors.card : ℝ)^2 * P.z ((2*x+1)*b) ≤
      8 * (1/4 : ℝ)^x := by
  have hcnt : (((primeProduct x).divisors.card : ℝ)) ≤ (2 : ℝ)^x := by
    rw [primeProduct_card, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (primeCount_le x)
  have hm : 2*x ≤ (2*x+1)*b := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hb)
  have hp : (4 : ℝ)^x ≤ P.E ^ ((2*x+1)*b) := by
    rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) P.two_lt_E.le _).trans
      (pow_le_pow_right₀ P.one_lt_E.le hm)
  have hz : P.z ((2*x+1)*b) ≤ (((4 : ℝ)^x)⁻¹)^2 :=
    pow_le_pow_left₀ (inv_pos.mpr (pow_pos P.E_pos _)).le (inv_anti₀ (by positivity) hp) _
  calc
    _ ≤ 8 * ((2 : ℝ)^x)^2 * (((4 : ℝ)^x)⁻¹)^2 := by
      exact mul_le_mul (by gcongr) hz (P.z_pos _).le (by positivity)
    _ = _ := by
      have he : ((2 : ℝ)^x)^2 = (4 : ℝ)^x := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [he, one_div, inv_pow]
      field_simp
      rw [← mul_pow]
      norm_num

theorem Shape.blocks (F : Shape) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b : ℕ, Odd b ∧ ∀ᶠ x : ℕ in atTop,
      ∃ N : ℕ, Block (F.q (stage b x)) ρ (number x) N := by
  let δ := log (1+ρ) / 3
  have hδ : 0 < δ := div_pos (log_pos (by linarith)) (by norm_num)
  obtain ⟨A,h₁,h₂⟩ := F.seed hδ
  refine ⟨A.base,A.odd,?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
    (by norm_num)).const_mul 8
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (lt_min hδ one_pos)] with x hx
  have hs := (F.P.tail_bound A.odd.pos x).trans_lt hx
  have hv := Seed.block (A := A) (show Odd (2*x+1) from ⟨x,rfl⟩)
    (primeProduct_odd x) hρ (by unfold δ; linarith : 3*δ ≤ log (1+ρ)) ⟨h₁,h₂⟩ hs
  rw [primeProduct_card] at hv
  exact hv

theorem stage_tendsto {b : ℕ} (hb : 0 < b) : Tendsto (stage b) atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro x
  exact (show x ≤ 2*x+1 by omega).trans
    ((Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_right _ (primeProduct_odd x).pos))

theorem Shape.q_tendsto (F : Shape) {b : ℕ} (hb : Odd b) :
    Tendsto (fun x ↦ (F.q (stage b x) : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun x ↦ F.q_large (stage_odd hb x))
    ((tendsto_pow_atTop_atTop_of_one_lt F.P.one_lt_E).comp (stage_tendsto hb.pos))

end BeyondBox.PellGaps
