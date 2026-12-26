module

public import BeyondBox.Dilation.Phase

/-!
# L¹ in the product variable for every fixed smooth translated difference
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Divisor BeyondBox.Pairs.Fourier
open scoped ContDiff Topology

namespace Dilation

variable {A B C D X δ t l q k K c u ε : ℝ} {r : ℚ} {Y i n : ℕ} {S : Finset ℕ}

variable {F : ℝ → ℂ}

theorem scope (hf : HasCompactSupport F) (t : ℝ) (hd : 0 ≤ D) (c : ℝ) :
    ∃ C : ℝ, 2 ≤ C ∧ c ≤ C ∧ D ≤ C^2 ∧ ∀ {X : ℝ}, 0 < X → ∀ r u,
      scopedTo (Size.separated (translate F t) (weight (sample r u c X D) (translate F t) X)
        (-log X)) ⌊C*X⌋₊ ⌊C*X⌋₊ := by
  obtain ⟨A,hA⟩ := (show IsCompact (tsupport F) from hf).isBounded.exists_norm_le
  have hb (z : ℝ) (hz : translate F t z ≠ 0) : |z| ≤ A + |t| := by
    by_cases he : F (z+t) = 0
    · have hp : F z ≠ 0 := fun h => hz (by rw [Fourier.translate,he,h,sub_self])
      exact (hA z (subset_tsupport F hp)).trans (le_add_of_nonneg_right (abs_nonneg t))
    have hp : |z+t| ≤ A := hA _ (subset_tsupport F he)
    linarith [abs_sub (z+t) t,show |z+t-t| = |z| by rw [add_sub_cancel_right]]
  let C := max (max 2 c) (max D (max (exp (A+|t|)) (D*exp (A+|t|))))
  have hC : 2 ≤ C := by unfold C; exact le_max_of_le_left (le_max_left _ _)
  refine ⟨C,hC,le_max_of_le_left (le_max_right _ _),?_,?_⟩
  · have hh : D ≤ C := le_max_of_le_right (le_max_left _ _)
    nlinarith
  intro X hx r u
  exact localize hb hx hd (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

theorem shift (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (hd : 0 ≤ D) (hc : 0 < c) (hf : HasCompactSupport F) (hg : ContDiff ℝ ∞ F)
    (t : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ u,
      ∑ w ∈ sample r u c X D, ‖value (translate F t) w (-log X)‖ ≤ ε * X := by
  obtain ⟨C,hC,hu,hm,hh⟩ := scope hf t hd c
  obtain ⟨K,B,hK,hB,he⟩ := Size.main t m hf hg
    (show 0 ≤ 4+3*C^2+c+C^2*c by positivity) hδ zero_le_one
  have ha := (decay (by norm_num : (0:ℝ)<1152)).comp eventually_clock
  have hs := ha.const_mul K
  rw [mul_zero] at hs
  have hb := scarce m a hC hδ hl hc hu (show 0 < ε/2/(B+1) by positivity)
  filter_upwards [eventually_clock.eventually he,hs.eventually (gt_mem_nhds (half_pos hε)),
    hb,eventually_gt_atTop (max 1 C)] with X he hs hb hx
  have h₁ := (le_max_left _ _).trans_lt hx
  have hx' := zero_lt_one.trans h₁
  have h₀ := hu.trans ((le_max_right _ _).trans hx.le)
  intro r hw u
  rw [absolute (sample_mono hm X c u r)]
  refine (he (hw.distributed h₁ (by linarith) (sq_nonneg C) hc.le h₀ u)
    (weight_bound _ _ _) _ _ (hh hx' r u)).trans ?_
  rw [recover h₁]
  have hn : K*exp (-72*clock X) < ε/2 := by
    change K*exp (-(1152/16)*clock X) < ε/2 at hs
    norm_num at hs
    rwa [neg_mul]
  have ht := hb r hw u
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < B+1)] at ht
  unfold sample at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hn.le hx'.le,
    Nat.cast_nonneg (α:=ℝ) (badRegion (clock X) (hits r u (c/X) ⌊C^2*X^2⌋₊) ⌊C*X⌋₊).card]

end Dilation

end BeyondBox.Pairs
