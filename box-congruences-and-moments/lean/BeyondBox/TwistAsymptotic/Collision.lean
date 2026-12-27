module

public import BeyondBox.TwistAsymptotic.Surface
public import BeyondBox.TwistAsymptotic.Limits

/-!
# The Salberger exponent for pairs from distinct orbits
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.TwistAsymptotic

theorem ShortRows.compare {A B : ℚ} {R : Finset ℚ} {D : Finset ℕ} {S : ℕ → Finset ℚ}
    {W H L : ℝ} (s : ShortRows A B D S W H)
    (hs : SimpleRoots A B) (hR : RootSet A B R) (h : ∀ d ∈ D, Eligible A B R (S d))
    (hL : 0 ≤ L)
    (hb : ∀ u : ℚ, u ≠ 0 → ∀ T : Finset (ℚ × ℚ × ℚ),
      (∀ p ∈ T, offSurface A B u H p) → (T.card : ℝ) ≤ L) :
    directions D S ≤ ((R.card + 1 : ℕ) : ℝ) * twists D S + W ^ 2 * L := by
  have hpair (k : ℕ) (hk : k ∈ s.M) (l : ℕ) (hl : l ∈ s.M) :
      (∑ d ∈ D, offPairs A B (S d) s.m k l) ≤ L := by
    have hu : (l : ℚ) / k ≠ 0 :=
      div_ne_zero (by exact_mod_cast s.nz _ hl) (by exact_mod_cast s.nz _ hk)
    rw [← s.pairs_card, ← card_image_of_injOn (s.chart_inj k l)]
    apply hb _ hu
    intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    exact s.chart_mem hv
  let E := fun d k l => offPairs A B (S d) s.m k l
  have hsum : (∑ d ∈ D, ∑ k ∈ s.M, ∑ l ∈ s.M, E d k l) ≤ W ^ 2 * L := by
    calc
      _ = ∑ k ∈ s.M, ∑ l ∈ s.M, ∑ d ∈ D, E d k l := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _k ∈ s.M, ∑ _l ∈ s.M, L :=
        sum_le_sum fun k hk => sum_le_sum (hpair k hk)
      _ = (s.M.card : ℝ) ^ 2 * L := by simp [sq, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s.card 2) hL
  rw [directions, twists, mul_sum]
  refine le_trans ?_ (add_le_add le_rfl hsum)
  rw [← sum_add_distrib]
  refine sum_le_sum fun d hd => row_upper hs hR (h d hd) ?_
  intro x hx
  have hm := (s.rep d hd x hx).1
  exact ⟨hm, s.nz _ hm⟩

/-- Summing over two moduli contributes `X^(2L)`. -/
private theorem collision_power {U V C β X : ℝ} (L : ℝ)
    (hU : 0 < U) (hC : 0 < C) (hx : 1 < X) (hux : U ≤ X) (hh : 1 < U * X ^ β) :
    (V * X ^ L) ^ 2 * (C * (U * X ^ β) ^ (3 / 2 : ℝ) * Real.log (U * X ^ β) ^ 4) ≤
      (V ^ 2 * C * U ^ (3 / 2 : ℝ) * (1 + β) ^ 4) * X ^ (L * 2 + β * (3 / 2)) *
        Real.log X ^ 4 := by
  have hX : 0 < X := by linarith
  have hlog : Real.log (U * X ^ β) ≤ (1 + β) * Real.log X := by
    rw [Real.log_mul hU.ne' (by positivity), Real.log_rpow hX]
    linarith [Real.log_le_log hU hux]
  calc
    _ ≤ (V * X ^ L) ^ 2 * (C * (U * X ^ β) ^ (3 / 2 : ℝ) * ((1 + β) * Real.log X) ^ 4) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_pos hh).le hlog 4)
          (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [Real.mul_rpow hU.le (by positivity), Real.rpow_add hX, Real.rpow_mul hX.le L,
        Real.rpow_two, Real.rpow_mul hX.le β]
      ring

/-- Height and square-part bounds that the directional input supplies
on vectors of height at most `(1/8 + α) log d`. -/
def ShortRange (A B : ℚ) (D : ℝ → Finset ℕ) (S : ℝ → ℕ → Finset ℚ) (α : ℝ) : Prop :=
  ∃ U V : ℝ, 0 < U ∧ ∀ᶠ X : ℝ in atTop, Nonempty
    (ShortRows A B (D X) (S X) (V * X ^ (4 * α)) (U * X ^ (1 / 4 + 2 * α)))

theorem interior_asymptotic {A B : ℚ} {R : Finset ℚ} {D : ℝ → Finset ℕ}
    {S : ℝ → ℕ → Finset ℚ} {α K : ℝ} {ℓ j : ℕ} (hα : 0 < α) (ha : α < 1 / 88)
    (hs : SimpleRoots A B) (hR : RootSet A B R) (hsal : SalbergerBound A B)
    (h : ∀ᶠ X in atTop, ∀ d ∈ D X, Eligible A B R (S X d))
    (hshort : ShortRange A B D S α)
    (hA : Tendsto (fun X => directions (D X) (S X) / mainScale ℓ X) atTop
      (𝓝 (((R.card + 1 : ℕ) : ℝ) * K * poly ℓ j (4 * α)))) :
    Tendsto (fun X => twists (D X) (S X) / mainScale ℓ X) atTop
      (𝓝 (K * poly ℓ j (4 * α))) := by
  obtain ⟨C, H₀, hC, hb⟩ := hsal
  obtain ⟨U, V, hU, hrows⟩ := hshort
  let β := 1 / 4 + 2 * α
  let L := 4 * α
  have hb' : 0 < β := by unfold β; positivity
  have hH : Tendsto (fun X : ℝ => U * X ^ β) atTop atTop :=
    (tendsto_rpow_atTop hb').const_mul_atTop hU
  have hexp : L * 2 + β * (3 / 2) < 1 / 2 := by unfold L β; linarith
  rw [mul_assoc] at hA
  refine direction_transfer (by positivity) hA
    (power_log_negligible hexp (V ^ 2 * C * U ^ (3 / 2 : ℝ) * (1 + β) ^ 4) 4 ℓ) ?_
  filter_upwards [h, hrows, hH.eventually_ge_atTop H₀, hH.eventually_gt_atTop 1,
    eventually_gt_atTop (1 : ℝ), eventually_ge_atTop U] with X hx hr hh h1 hX hux
  obtain ⟨s⟩ := hr
  refine ⟨count_lower hR hx, ?_⟩
  refine le_trans ?_ (add_le_add le_rfl (collision_power (V := V) L hU hC hX hux h1))
  exact s.compare hs hR hx (by positivity) (fun u hu => hb u _ hu hh)

end BeyondBox.TwistAsymptotic
