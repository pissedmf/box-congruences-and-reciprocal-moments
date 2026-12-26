module

public import BeyondBox.Limit.HeathBrown

/-!
# The conjecture with Heath-Brown's original approximation condition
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

def Diophantine (α : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ p : ℤ,
    C * (q:ℝ)^(-2-ε) ≤ |α-p/q|

theorem Diophantine.below (h : Diophantine α) : Below α := by
  obtain ⟨C,hC,hu⟩ := h (1/4) (by norm_num)
  refine ⟨?_,5/2,by norm_num,by norm_num,?_⟩
  · rintro ⟨r,rfl⟩
    have ht := hu r.den r.den_pos r.num
    rw [Rat.cast_def,sub_self,abs_zero] at ht
    have hp := r.den_pos
    exact (show 0 < C*(r.den:ℝ)^(-2-(1:ℝ)/4) by positivity).not_ge ht
  intro hb
  have hh := hb.frequently_lt_rpow_neg (by norm_num : (19:ℝ)/8 < 5/2)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨n,⟨p,_,hp⟩,hn,he⟩ := (hh.and_eventually
    ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (gt_mem_nhds hC)))).exists
  change (n:ℝ)^(-(1/8:ℝ)) < C at he
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [show -(19/8:ℝ)= -(1/8) + (-2-1/4) by norm_num,rpow_add hn'] at hp
  exact hp.not_ge ((mul_le_mul_of_nonneg_right he.le (by positivity)).trans (hu n hn p))

/-- Theorem in the normalization of arXiv:0904.0714, Conjecture 1. -/
theorem conjecture_one (m : Mertens) (a : Tail.Mean) (h : Diophantine α) (hs : 0 ≤ s) :
    Tendsto (statistic α s) atTop (𝓝 s) :=
  pair_correlation m a h.below hs

end Limit

end BeyondBox.Pairs
