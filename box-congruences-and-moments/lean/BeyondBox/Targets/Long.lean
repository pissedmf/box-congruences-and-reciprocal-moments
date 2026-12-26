module

public import BeyondBox.Targets.Uniform

/-!
# The large denominator case, including arbitrarily many complete turns
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Thin
open scoped Topology

namespace Targets

variable {a z : ℤ} {q h i j k d m n u v : ℕ} {x y A B C X ε ρ η θ δ H : ℝ} {r : ℚ}

open BeyondBox.Pairs.Dilation PrimeBins

private theorem combine {f : ℕ → ℝ} (hd : 0 < d) (hh : 1 ≤ H) (hx : 0 < X)
    (hp : 0 < (q:ℝ)) (he : (d:ℝ)*(1/H/X) = (k:ℝ)/q)
    (hf : ∀ j, |f j/(X/H) - B/X| < ε) :
    |(q:ℝ)*(∑ j ∈ range d, f j)-(k:ℝ)*B*X| < ε*k*X^2 := by
  have hs := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne') fun j _ => hf j
  have ht := (abs_sum_le_sum_abs _ _).trans_lt hs
  rw [sum_sub_distrib,← Finset.sum_div,sum_const,sum_const,card_range,nsmul_eq_mul,
    nsmul_eq_mul] at ht
  have hH : 0 < H := by linarith
  have hl : (k:ℝ) = q*d/(H*X) := by rw [eq_div_iff (by positivity)]; field_simp at he; linarith
  rw [hl]
  have hu := mul_lt_mul_of_pos_left ht (show (0:ℝ) < q*(X/H) by positivity)
  rw [← abs_of_pos (show (0:ℝ) < q*(X/H) by positivity),← abs_mul,
    abs_of_pos (show (0:ℝ) < q*(X/H) by positivity)] at hu
  convert hu using 1
  · congr 1
    field_simp
  field_simp

theorem long (mt : Mertens) (a : Tail.Mean) (s : Shiu)
    (hδ : 0 < δ) (hl : δ ≤ 1/2) (hρ : 0 < ρ) (hu : ρ < 1/2)
    (hA : 0 < A) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r, Window n δ r → ∀ m k : ℕ, A*n ≤ (m:ℝ) → (m:ℝ) ≤ C*n →
      (r.den:ℝ) ≤ k*n*exp ((1/2-ρ)*time n) → ∀ z : ℤ,
      |(r.den:ℝ)*block r.num z r.den m n k - (k:ℝ)*m*n| < ε*k*(n:ℝ)^2 := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (uniform mt a s hδ hl hρ hA C he),
    ht.eventually (eventually_gt_atTop (0:ℝ)),
    (late.comp ht).eventually (eventually_ge_atTop (log 2/(1/2-ρ)))]
    with n hn hx hm r hr m k h₁ h₂ h₃ z
  change 0 < (n:ℝ) at hx
  change log 2/(1/2-ρ) ≤ time n at hm
  have hb : 2 ≤ exp ((1/2-ρ)*time n) :=
    (Real.log_le_iff_le_exp (by norm_num)).mp (by
      rw [mul_comm]; exact (div_le_iff₀ (by linarith : 0 < 1/2-ρ)).mp hm)
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hk : 0 < (k:ℝ) := by
    by_contra! ht'
    exact (hp.trans_le h₃).not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ht' hx.le) (exp_pos _).le)
  obtain ⟨d,H,hd,hh,hH,ht⟩ := length_choice hx hp hk hb h₃
  rw [partition hx hh ht]
  apply combine hd hh hx hp ht
  intro j
  exact hn r hr H ⟨hh,hH⟩ _ _ ((le_div_iff₀ hx).mpr h₁) ((div_le_iff₀ hx).mpr h₂)

end Targets

end BeyondBox.Pairs
