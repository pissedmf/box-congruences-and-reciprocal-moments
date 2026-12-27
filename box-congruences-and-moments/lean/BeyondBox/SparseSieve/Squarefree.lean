module

public import BeyondBox.SparseSieve.Distribution
public import BeyondBox.SparseSieve.Weighted
public import BeyondBox.SparseSieve.Budget
public import BeyondBox.Tail.Divisor

/-!
# Squarefree three-prime denominators with a power-sized grid
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter BeyondBox.Pairs.PrimeBins

/-- The absolute bound on divisors is derived from the library's elementary
estimate. Its use for short vectors includes non-squarefree moduli. -/
theorem divisor_budget :
    ∀ᶠ L : ℝ in atTop, DivBound (mag L 70) (mag L 0.02) := by
  filter_upwards [mag_absorb (Pairs.Tail.cost (1/10000))
    (show (0.007:ℝ)<0.02 by norm_num)] with L h
  intro n hn hsize
  have hh := Pairs.Tail.pointwise hn (by norm_num : 0 < (1:ℝ)/10000) (by norm_num)
  refine hh.trans (le_trans ?_ h)
  have hl := log_le_log (Nat.cast_pos.mpr hn) hsize
  rw [log_mag] at hl
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (exp_pos _).le

theorem coefficient_budget {q₀ q₁ : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (h₀ : 0 < q₀) (h₁ : 0 < q₁)
    (hu : (q₀:ℝ) ≤ mag L 31.001) (hv : (q₁:ℝ) ≤ mag L 31.001)
    (hb : DivBound (mag L 70) (mag L 0.02)) :
    ((q₀*q₁).primeFactors.card:ℝ) ≤ mag L 0.02 := by
  have hp := Nat.mul_pos h₀ h₁
  have hs : (q₀*q₁).primeFactors ⊆ (q₀*q₁).divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors h,hp.ne'⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card hs)) (hb _ hp ?_)
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul hu hv (by positivity) (mag_pos _ _).le) ?_
  rw [mag_mul]
  exact mag_mono hL (by norm_num)

/-- C04 Proposition (squarefree denominators). The estimate is uniform in
all coprime coefficient pairs in a small fixed band about the target size. -/
theorem squarefree_grid (hl : LowerSieve) (hu : UpperSieve) (hm : Mertens) :
    ∀ᶠ L : ℝ in atTop, ∀ (q₀ q₁ : ℕ), q₀.Coprime q₁ →
      mag L 31 ≤ q₀ → (q₀:ℝ) ≤ mag L 31.001 →
      mag L 31 ≤ q₁ → (q₁:ℝ) ≤ mag L 31.001 →
      mag L 17.8 / (10000 * L) ≤
        ((family q₀ q₁ (mag L 8.9) (mag L 7.48)).card:ℝ) := by
  obtain ⟨L₀,hweighted⟩ := weighted_sieve hl hu hm
  filter_upwards [divisor_budget, margin_after_losses,
    mag_absorb 4 (show (39.901:ℝ)<39.91 by norm_num),
    mag_absorb 3 (show (8.9:ℝ)<31 by norm_num),
    mag_absorb 2 (show (39.801:ℝ)<70 by norm_num),
    eventually_ge_atTop L₀, eventually_gt_atTop (0:ℝ)]
    with L hb hmargin hsize hlarge hvec hL₀ hL
  intro q₀ q₁ hq h₀ hu₀ h₁ hu₁
  have hT := mag_pos L 8.9
  have hH := mag_pos L 8.8
  have hbig : 2 * mag L 8.9 < (q₀:ℝ) := by linarith
  have hq₀ := Nat.cast_pos.mp ((mag_pos L 31).trans_le h₀)
  have hq₁ := Nat.cast_pos.mp ((mag_pos L 31).trans_le h₁)
  have hB : 1 ≤ mag L 0.02 := (mag_one hL (by norm_num)).le
  have hX := fun x hx => sieve_size hu₀ hu₁ hsize (x:=x) hx
  have hpos := fun x hx => form_pos (q₁:=q₁) hT.le (x:=x) hx hq₀
  have hv : mag L 8.8 * ((q₀:ℝ)+q₁) ≤ mag L 70 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hu₀ hu₁) hH.le) ?_
    rw [mul_add,mag_mul,show (8.8:ℝ)+31.001=39.801 by norm_num]
    linarith
  have hd : mag L 8.8 * mag L 8.8 = mag L 17.6 := by rw [mag_mul]; norm_num
  have hcost := distribution_cost hT hq hH
    ((mag_lt hL (by norm_num : (8.8:ℝ)<31)).trans_le h₀) hv (mag_pos _ _).le hb
  have hsieve := hweighted (grid (mag L 8.9)) (form q₀ q₁) (mag L 8.9 * mag L 8.9)
    (mag L 8.8 * mag L 8.8) hpos (by positivity)
    (by rw [hd]; exact mag_one hL (by norm_num))
    (by rw [hd,log_mag]; linarith) (by
      intro x hx
      have hh := log_le_log (Nat.cast_pos.mpr (hpos x hx)) (hX x hx)
      rw [log_mag] at hh
      rw [hd,log_mag]
      linarith)
  let s := candidates (grid (mag L 8.9)) (form q₀ q₁) (log (mag L 8.8 * mag L 8.8))
  have hs : s ⊆ grid (mag L 8.9) := (filter_subset _ _).trans (filter_subset _ _)
  have he : exp (ρ * log (mag L 8.8 * mag L 8.8)) = mag L 7.48 := by
    rw [hd,log_mag,mag]
    unfold ρ
    congr 1
    ring
  have hr (x) (hx : x ∈ s) : rough (mag L 7.48) (form q₀ q₁ x) := by
    rw [← he]
    exact (mem_filter.mp (mem_filter.mp hx).1).2
  have hh := clear_candidates hT (mag_pos L 7.48) (mag_pos L 17.5) (mag_pos L 4.91).le
    (by rw [mag_sq,mag_mul]; exact mag_mono hL.le (by norm_num) :
      mag L 39.91 ≤ mag L 4.91 * mag L 17.5 ^ 2) hq hq₁ hbig hX hB
    (fun n hn hx => hb n hn (hx.trans (mag_mono hL.le (by norm_num))))
    (coefficient_budget hL.le hq₀ hq₁ hu₀ hu₁ hb) hs hr (fun _ h => (mem_filter.mp h).2)
  unfold budget at hmargin
  unfold s at hh
  linarith only [hmargin,hcost,hsieve,hh]

end BeyondBox.SparseSieve
