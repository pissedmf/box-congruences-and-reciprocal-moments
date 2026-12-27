module

public import BeyondBox.HyperTransfer.Convergents
public import BeyondBox.HyperTranslate.Interface

/-!
# Approximating at the endpoint by a continued-fraction crossing
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open BeyondBox.HyperTranslate Endpoint

variable {α β σ b : ℝ} {r : ℚ}

theorem close_error (hc : Arc.close α r) : |α-(r : ℝ)| ≤ 1 / (r.den : ℝ)^2 := by
  have hp : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  rw [Rat.cast_def, sub_div' hp.ne', abs_div, abs_of_pos hp, sq,
    div_mul_eq_div_div, one_div]
  exact div_le_div_of_nonneg_right hc hp.le

theorem buffer_scale (β : ℝ) :
    Tendsto (fun n : ℕ => log ((n:ℝ)^β * log n) / log n) atTop (𝓝 β) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_add β
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl := log_pos hp
  change β + log (log n) / log n = _
  rw [log_mul (by positivity) hl.ne',log_rpow (zero_lt_one.trans hp)]
  field_simp

/-- Any convergent crossing a given growing threshold inherits its power scale. -/
theorem crossed_scale {i : ℕ → ℕ} {X : ℕ → ℝ} (h : TypeTwo α)
    (hx : Tendsto X atTop atTop)
    (hl : Tendsto (fun n => log (X n)/log n) atTop (𝓝 β))
    (hu : ∀ n, X n ≤ (α.convergent (i n+1)).den)
    (hd : ∀ n, 1 < X n → ((α.convergent (i n)).den:ℝ) < X n) :
    logScale id (fun n => (α.convergent (i n+1)).den) β := by
  have hi : Tendsto i atTop atTop := by
    rw [tendsto_atTop]
    intro k
    filter_upwards [hx.eventually (eventually_gt_atTop ((α.convergent (k+1)).den:ℝ))] with n hn
    apply le_of_not_gt
    intro hlt
    have hm : StrictMono (fun j : ℕ => (α.convergent (j+1)).den) :=
      strictMono_nat_of_lt_succ (CF.increase h.irrational)
    exact hn.not_ge ((hu n).trans (Nat.cast_le.mpr (hm hlt).le))
  have ht := (h.convergent_growth.comp hi).mul hl
  rw [one_mul] at ht
  unfold logScale
  simp only [id_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht ?_ ?_
  · filter_upwards [hx.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop (1:ℕ)] with n hn hp
    exact div_le_div_of_nonneg_right (log_le_log hn (hu n))
      (log_pos (by exact_mod_cast hp : (1:ℝ) < n)).le
  have hq := (Endpoint.den.comp (CF.tends h.irrational)).comp hi
  filter_upwards [hq.eventually (eventually_gt_atTop 1),
    hx.eventually (eventually_gt_atTop 1),eventually_gt_atTop (1:ℕ)] with n hp hX hn
  let q := (α.convergent (i n)).den
  let Q := (α.convergent (i n+1)).den
  have hp' : 1 < (q:ℝ) := by
    change 1 < q at hp
    exact_mod_cast hp
  have hQ : 1 < (Q:ℝ) := hX.trans_le (hu n)
  have hlog := log_pos hp'
  have hnlog := log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  change log Q / log n ≤ (log Q / log q) * (log (X n) / log n)
  calc
    _ = (log Q / log q) * (log q / log n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans hp') (hd n hX).le) hnlog.le)
      (div_nonneg (log_pos hQ).le hlog.le)

theorem phase_limit {v : ℕ → ℚ}
    (hβ : 2+σ ≤ 2*β)
    (hl : ∀ n : ℕ, (n : ℝ)^β * log n ≤ (v n).den)
    (hc : ∀ n, Arc.close α (v n)) :
    Tendsto (fun n => |α-(v n : ℝ)| * ((n : ℝ)^2 * (n : ℝ)^σ)) atTop (𝓝 0) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu := tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop (ht.atTop_mul_atTop₀ ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl' := log_pos hn'
  have hi : (n : ℝ)^2 * (n : ℝ)^σ ≤ ((n : ℝ)^β)^2 := by
    rw [← rpow_two, ← rpow_add hp, sq, ← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hn'.le (by linarith)
  refine (mul_le_mul (close_error (hc n)) hi (by positivity) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (hl n) 2))
    (sq_nonneg _)).trans_eq ?_
  change _ = 1 / (log n * log n)
  field_simp

/-- The rational coefficient may depend on the sample size at every step. -/
structure Approximates (α σ b : ℝ) (r : ℕ → ℚ) : Prop where
  buffer : ∀ n : ℕ, (n:ℝ)^(1/b) * log n ≤ (r n).den
  close : ∀ n, Arc.close α (r n)
  large : Tendsto (fun n => (r n).den) atTop atTop
  scale : logScale id (fun n => (r n).den) (1/b)
  phase : Tendsto (fun n => |α-(r n : ℝ)| * ((n : ℝ)^2 * (n : ℝ)^σ)) atTop (𝓝 0)

/-- For large sample sizes the first continued-fraction denominator at or above the logarithmic
buffer yields the desired scale and a vanishing phase error, including at equality. -/
theorem approximants (h : TypeTwo α) (hb : Admissible σ b) :
    ∃ i : ℕ → ℕ, Approximates α σ b (fun n => α.convergent (i n+1)) := by
  let β := 1/b
  have hp : 0 < β := one_div_pos.mpr hb.bp
  choose i hu hd using fun n : ℕ => first_cross h.irrational ((n : ℝ)^β * log n)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun n : ℕ => (n:ℝ)^β * log n) atTop atTop :=
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).atTop_mul_atTop₀ ht
  have hc (n : ℕ) := convergent_close h.irrational (i n+1)
  refine ⟨i,hu,hc,?_,crossed_scale h hx (buffer_scale β) hu hd,phase_limit hb.phase hu hc⟩
  exact (tendsto_natCast_atTop_iff (R:=ℝ)).mp (tendsto_atTop_mono hu hx)

end BeyondBox.HyperTransfer
