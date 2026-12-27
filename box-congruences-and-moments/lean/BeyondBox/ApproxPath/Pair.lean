module

public import BeyondBox.ApproxPath.Scale
public import BeyondBox.ApproxPath.Uniform
public import BeyondBox.ApproxPath.Denominators
public import BeyondBox.ApproxPath.Transfer
public import BeyondBox.DigitPath.Fraction

/-!
# The pair law from eventually passing the close-approximant lists
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.DigitPath BeyondBox.MultiplierMoment
open scoped Classical

namespace BeyondBox.ApproxPath

variable {p : Profile} {α γ σ d ω s : ℝ} {j : ℤ} {N : ℕ} {r : ℚ}

theorem six_close (hj : j ∈ signs) (hr : |α-(r:ℝ)| ≤ 1/(r.den:ℝ)^2)
    (hq : 4 ≤ ((j*r:ℚ).den:ℝ)^γ) :
    ∃ k : ℤ, |j*α-(residue (j*r):ℝ)/(j*r:ℚ).den-k| ≤ ((j*r:ℚ).den:ℝ)^(-2+γ) := by
  let u := (j*r:ℚ)
  have hd : (0:ℝ) < u.den := by exact_mod_cast u.den_pos
  have ht : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hu : (u.den:ℝ) ≤ r.den := by exact_mod_cast (den_dilate hj r).1
  have h₁ : |(j:ℝ)| ≤ 4 := by
    exact_mod_cast (show |j| ≤ 4 by have := (sign_info hj).2; rw [abs_le]; omega)
  refine ⟨u.num/u.den,?_⟩
  rw [← sub_add_eq_sub_sub,← split_integer u]
  have he : (u:ℝ) = (j:ℝ)*(r:ℝ) := by simp [u]
  rw [he,← mul_sub,abs_mul]
  change _ ≤ (u.den:ℝ)^(-2+γ)
  rw [Real.rpow_add hd,Real.rpow_neg hd.le,Real.rpow_two,mul_comm _ ((u.den:ℝ)^γ)]
  refine (mul_le_mul h₁ hr (abs_nonneg _) (by norm_num)).trans ?_
  change 4 ≤ (u.den:ℝ)^γ at hq
  rw [one_div]
  gcongr

theorem Six.at_scale (h : Six p α γ) (hg : 0 < γ)
    (hw : Slack p σ d ω) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℚ, 4*(N:ℝ)^d ≤ r.den → (r.den:ℝ) ≤ (N:ℝ)^(d+ω) →
      |α-(r:ℝ)| ≤ 1/(r.den:ℝ)^2 → ∀ j ∈ signs, BoxTest (j*r) N s σ (2*ω) (16*s+4) := by
  have hd : 0 < d := by linarith [hw.phase,hw.hs]
  have hb : ∀ᶠ q : ℕ in atTop, ∀ j ∈ signs, ∀ a : ℕ,
      (∃ k : ℤ, |j*α-(a:ℝ)/q-k| ≤ (q:ℝ)^(-2+γ)) → a ∉ p.raw q :=
    (eventually_all_finset signs).mpr h
  have hg' := (tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 (hb.and (hg'.eventually (eventually_ge_atTop 4)))
  have ht := (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  filter_upwards [hw.side_band hs,ht.eventually (eventually_ge_atTop (Q:ℝ))]
    with N hN hq
  intro r hl hu hr j hj
  let u := (j*r:ℚ)
  obtain ⟨h₁,h₂⟩ := den_dilate hj r
  have hh : (r.den:ℝ) ≤ 4*u.den := by exact_mod_cast h₂
  have hq' : (N:ℝ)^d ≤ u.den := by linarith
  have hq'' : (u.den:ℝ) ≤ (N:ℝ)^(d+ω) := (Nat.cast_le.mpr h₁).trans hu
  have hz := hQ u.den (Nat.cast_le.mp (le_trans hq hq'))
  have hm := hz.1 j hj _ (six_close hj hr hz.2)
  have hw' := hN _ hq' hq''
  have ha : residue u ∈ units u.den :=
    mem_filter.mpr ⟨mem_range.mpr (residue_lt u),(residue_coprime u).symm⟩
  apply BoxTest.of_mod u N s σ (2*ω) _ hw'.lo
  exact fun t ht ht' x y hx hy => hw'.all_error ha hm ht ht' hx hy

theorem Six.irrational_pair (h : Six p α γ) (hg : 0 < γ)
    (hw : Slack p σ d ω) (hd : Denominators α) (hs : 0 < s) :
    PairSaving α σ ω s := by
  apply ApproxTest.pair (ρ:=2*ω) _ hw.hs hw.pos hs le_rfl hw.small
  refine ⟨16*s+4,by positivity,?_⟩
  filter_upwards [h.at_scale hg hw hs,hd d ω (by linarith [hw.phase,hw.hs]) hw.pos,
    eventually_gt_atTop (0:ℕ)] with N hN hh hn
  obtain ⟨r,hl,hu,hr⟩ := hh
  refine ⟨r,hr.trans ?_,hN r hl hu hr⟩
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hle : (N:ℝ)^d ≤ r.den := by linarith [show 0 < (N:ℝ)^d by positivity]
  calc
    _ ≤ 1/((N:ℝ)^d)^2 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) hle _)
    _ = (N:ℝ)^(-(d*2)) := by
      rw [Real.rpow_neg (by positivity),Real.rpow_mul (by positivity),Real.rpow_two,one_div]
    _ ≤ (N:ℝ)^(-2-σ-ω) :=
      Real.rpow_le_rpow_of_exponent_le hp (by linarith [hw.approx])
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)

end BeyondBox.ApproxPath
