module

public import BeyondBox.Windows.Quadratic
public import BeyondBox.Limit.HeathBrown

/-!
# A uniform centered law and the little-o minimum gap
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Limit BeyondBox.Pairs.Dilation
open scoped Topology

namespace Thin

variable {α u l A B C X δ t c ε η ρ H : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}
variable {R D : ℝ → ℝ → Prop} {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}
variable {s z d e : ℝ} {n p q m : ℕ}

def hitsZero (α s H : ℝ) (N : ℕ) (w : ℕ) :=
  ∃ z : ℤ, |α*w-z| ≤ s/H/N

theorem centered (m : Mertens) (a : Tail.Mean) (sh : Shiu) (hρ : 0 < ρ)
    (hi : Irrational α) (h : Limit.exponent α < (3:ℝ)) (hs : 0 < s) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ H, Range ρ N H →
      |((pairs (hitsZero α s H N) N).card:ℝ)/(N/H) - s| < ε := by
  filter_upwards [Thin.quadratic m a sh hρ ((below_iff hi).mpr h)
    (show 0 < 2*s by positivity) he] with N hh
  intro H hH
  have ht := hh H hH _ _ (on_closed α (-(s/H/N)) (2*s/H/N))
  have he : hitsZero α s H N = closed α (-(s/H/N)) (2*s/H/N) := by
    funext w
    simp only [hitsZero,closed,Set.mem_Icc,abs_le,show -(s/H/N)+2*s/H/N=s/H/N by ring]
  rw [he]
  rwa [show 2*s/2=s by ring] at ht

theorem minimum (m : Mertens) (a : Tail.Mean) (sh : Shiu) (hρ : 0 < ρ)
    (hi : Irrational α) (h : Limit.exponent α < (3:ℝ)) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, ∀ H, Range ρ N H → ∃ i j : ℕ, 0 < i ∧ i < j ∧ j ≤ N ∧
      ∃ z : ℤ, |α*((j^2-i^2:ℕ):ℝ)-z| < s/H/N := by
  filter_upwards [Thin.centered m a sh hρ hi h (half_pos hs) (half_pos hs),
    eventually_gt_atTop (0:ℕ)] with N hh hN
  intro H hH
  have h₀ := (abs_lt.mp (hh H hH)).1
  have hp := zero_lt_one.trans_le hH.1
  have hn : 0 < (pairs (hitsZero α (s/2) H N) N).card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_div] at h₀
    linarith
  obtain ⟨⟨i,j⟩,hv⟩ := card_pos.mp hn
  obtain ⟨hi,hj,hk,z,hz⟩ := mem_pairs.mp hv
  exact ⟨i,j,hi,hj,hk,z,hz.trans_lt
    (div_lt_div_of_pos_right (div_lt_div_of_pos_right (by linarith) hp) (by positivity))⟩

end Thin

end BeyondBox.Pairs
