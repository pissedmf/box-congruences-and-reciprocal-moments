module

public import BeyondBox.Limit.Quadratic

/-!
# Heath-Brown's Conjecture 1 and the range below exponent three

The two literature inputs are PrimeBins.Mertens and Tail.Mean.
See D. R. Heath-Brown, arXiv:0904.0714, Conjecture 1.
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

variable {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}

variable {s z d e : ℝ} {n : ℕ}

variable {p q m : ℕ}

/-- Supremum in the extended reals. Infinitely many denominators are
required, and the approximation has leading constant exactly one. -/
def exponent (α : ℝ) : EReal :=
  sSup {z : EReal | ∃ p : ℝ, z = p ∧
    ∃ᶠ n : ℕ in atTop, ∃ a : ℤ, α ≠ a/n ∧ |α-a/n| < (n:ℝ)^(-p)}

theorem le_exponent (h : LiouvilleWith t α) : (t:EReal) ≤ exponent α := by
  by_contra! he
  obtain ⟨κ,h₁,h₂⟩ := EReal.exists_between_coe_real he
  exact h₁.not_ge (le_sSup (s:={z : EReal | ∃ p : ℝ, z = p ∧
    ∃ᶠ n : ℕ in atTop, ∃ a : ℤ, α ≠ a/n ∧ |α-a/n| < (n:ℝ)^(-p)})
    ⟨κ,rfl,h.frequently_lt_rpow_neg (EReal.coe_lt_coe_iff.mp h₂)⟩)

theorem below_iff (h : Irrational α) : Below α ↔ exponent α < (3:ℝ) := by
  constructor
  · rintro ⟨_,κ,hk,hk',hn⟩
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.mpr hk')
    apply sSup_le
    rintro z ⟨p,rfl,hp⟩
    have hi : LiouvilleWith p α := by
      refine ⟨1,hp.mono ?_⟩
      rintro n ⟨a,ha,he⟩
      exact ⟨a,ha,by rwa [one_div,← rpow_neg (by positivity)]⟩
    exact EReal.coe_le_coe_iff.mpr (le_of_not_ge fun ht => hn (hi.mono ht))
  intro ht
  obtain ⟨κ,h₁,h₂⟩ := EReal.exists_between_coe_real (max_lt ht
    (EReal.coe_lt_coe_iff.mpr (by norm_num : (1:ℝ)<3)))
  exact ⟨h,κ,EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt (le_max_right _ _) h₁),
    EReal.coe_lt_coe_iff.mp h₂,fun hi =>
      (lt_of_le_of_lt (le_max_left _ _) h₁).not_ge (le_exponent hi)⟩

theorem below_three (m : Mertens) (a : Tail.Mean) (hi : Irrational α)
    (h : exponent α < (3:ℝ)) (hs : 0 ≤ s) :
    Tendsto (statistic α s) atTop (𝓝 s) :=
  pair_correlation m a ((below_iff hi).mpr h) hs

/-- The centered statement for Diophantine α, including s = 0. -/
theorem heath_brown (m : Mertens) (a : Tail.Mean) (hi : Irrational α)
    (h : exponent α = (2:ℝ)) (hs : 0 ≤ s) :
    Tendsto (statistic α s) atTop (𝓝 s) :=
  below_three m a hi (h.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))) hs

end Limit

end BeyondBox.Pairs
