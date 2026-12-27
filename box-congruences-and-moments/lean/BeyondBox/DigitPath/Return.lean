module

public import BeyondBox.DigitPath.Good
public import BeyondBox.CommonFrequency.DigitTest

/-!
# Returning to the prescribed centre with a power saving
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open BeyondBox.ApproxPath BeyondBox.CommonFrequency

variable {f : ℕ → ℕ} {bad : Bad} {N : ℕ} {s : ℝ}

private theorem phase (h : law32.Valid f) (n : ℕ) (hN : 0 < N)
    (hl : (N:ℝ)^(1.551:ℝ) ≤ (rat f n).den) :
    |value f - (rat f n:ℝ)| ≤ (N:ℝ)^((-2:ℝ)-1.1-0.002) := by
  have hp : 0 < (N:ℝ)^(1.551:ℝ) := by positivity
  refine (h.approx n).trans ((div_le_div_of_nonneg_left zero_le_one
    (pow_pos hp 2) (pow_le_pow_left₀ hp.le hl 2)).trans ?_)
  rw [one_div,← Real.rpow_mul_natCast (by positivity),← Real.rpow_neg (by positivity)]
  norm_num

private theorem reduced_large (hN : 0 < N)
    (h : 4 ≤ (N:ℝ)^(0.431:ℝ)) :
    (N:ℝ)^((1.1:ℝ)+2*0.01) ≤ (N:ℝ)^(1.551:ℝ)/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← Real.rpow_add (by positivity)]
  norm_num

theorem approx32 (d : DigitTest bad) (h : law32.Valid f)
    (hf : {q | Hit f (test32 bad q)}.Finite) (hs : 0 < s) :
    ApproxTest (value f) 1.1 0.01 0.002 s := by
  obtain ⟨Q,hQ⟩ := eventually_pass h d.1 hf
  obtain ⟨C,hC,hc⟩ := d.2 s hs
  have hu (t : ℝ) (ht : 0 < t) : Tendsto (fun n : ℕ => (n:ℝ)^t) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hc,eventually_gt_atTop (0:ℕ),
    (hu 1.551 (by norm_num)).eventually (eventually_gt_atTop 1),
    (hu 1.551 (by norm_num)).eventually (eventually_ge_atTop (Q:ℝ)),
    (hu 0.431 (by norm_num)).eventually (eventually_ge_atTop 4)] with N ht hN hx hq hv

  obtain ⟨m,hm,hl⟩ := h.first hx
  let r := rat f (m+1)
  have hq' : Q ≤ r.den := by exact_mod_cast (show (Q:ℝ) ≤ r.den from le_trans hq hl)
  have hr : (r.den:ℝ) ≤ 33*(N:ℝ)^(1.551:ℝ) := by
    have hh : (r.den:ℝ) ≤ 33*(rat f m).den := by
      exact_mod_cast (show r.den ≤ 33*(rat f m).den from h.den_upper m)
    exact hh.trans (mul_le_mul_of_nonneg_left hm.le (by norm_num))
  refine ⟨r,(phase h _ hN hl).trans (le_mul_of_one_le_left (by positivity) (by linarith)),?_⟩
  intro j hj
  let u := (j*r:ℚ)
  have hi := den_dilate hj r
  have hl' : (N:ℝ)^(1.551:ℝ)/4 ≤ u.den := by
    have hu' : (r.den:ℝ) ≤ 4*u.den := by exact_mod_cast hi.2
    change (N:ℝ)^(1.551:ℝ) ≤ r.den at hl
    linarith
  have hr' : (u.den:ℝ) ≤ 33*(N:ℝ)^(1.551:ℝ) :=
    (Nat.cast_le.mpr hi.1).trans hr
  refine BoxTest.of_mod u _ _ _ _ _ ((reduced_large hN hv).trans hl') ?_
  intro t ha hb x y hx hy
  have hh := ht _ _ u.den_pos (residue_lt u) (residue_coprime u)
    (hQ _ hq' j hj) hl' hr' t ha hb x y hx hy
  rw [show (2:ℝ)-1.1-0.01 = 0.89 by norm_num]
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end BeyondBox.DigitPath
