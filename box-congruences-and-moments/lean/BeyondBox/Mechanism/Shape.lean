module

public import BeyondBox.Mechanism.Quadruples

/-!
# The region of possible square factors
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Multiplicity

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

open Spectrum Correlation

variable {d e w g q v G : ℕ} {B A : ℝ}

def cost (g m : ℕ) := (g:ℝ)^4*m^3

theorem small_or_large (hN : 0 < N) (hq : 0 < q) (hg : Largest q g) (hc : 0 < c)
    (h : Few N A) (ha : 0 < A) (hh : c*N ≤ total N q) :
    ∃ m : ℕ, 0 < m ∧ q = g^2*m ∧ cost g m ≤
      ((50*A^3/c)^3+50*A^3/c)*N^3 := by
  obtain ⟨m,hm⟩ := hg.2.1
  have hi := hg.1
  have h₀ : (1:ℝ) ≤ g := by exact_mod_cast hi
  refine ⟨m,Nat.pos_of_mul_pos_left (hm ▸ hq),hm,?_⟩
  have he : (q:ℝ)^3 = cost g m*g^2 := by rw [hm,cost]; push_cast; ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (g:ℝ)^2)
  rw [← he,add_mul,add_mul]
  rcases many_forces hN hq hg hc h ha hh with hl | hl
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hu := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) q) hl 3
    rw [mul_pow] at hu
    exact hu.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₀))
  exact hl.trans (le_add_of_nonneg_left (by positivity))

theorem shapes (hc : 0 < c) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N q : ℕ, 0 < N → 0 < q → c*N ≤ total N q →
      ∃ g m : ℕ, 0 < g ∧ 0 < m ∧ q = g^2*m ∧ cost g m ≤ C*(N:ℝ)^(3+ε) := by
  obtain ⟨A,hA,ha⟩ := BoxMoments.Widths.few_divisors (by positivity : 0 < ε/9)
  have hp : 0 < A := zero_lt_one.trans_le hA
  let K := 50*A^3/c
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K^3+K,by positivity,fun N q hN hq ht => ?_⟩
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hf : Few N (A*(N:ℝ)^(ε/9)) := fun w hw => ha w N (seg.mp hw).1 hN (.inr (seg.mp hw).2)
  obtain ⟨g,hg⟩ := largest hq
  obtain ⟨m,hm,hq',hub⟩ := small_or_large hN hq hg hc hf (by positivity) ht
  refine ⟨g,m,hg.1,hm,hq',hub.trans ?_⟩
  let r := (N:ℝ)^(ε/9)
  have hr : 1 ≤ r := Real.one_le_rpow hn (by positivity)
  have h₁ : (N:ℝ)^(3+ε) = N^3*r^9 := by
    rw [rpow_add (by positivity),show (3:ℝ)=↑(3:ℕ) by norm_num,rpow_natCast]
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h₂ : 50*(A*r)^3/c = K*r^3 := by unfold K; ring
  rw [h₁,h₂,mul_pow,← pow_mul,show 3*3 = 9 by decide]
  calc
    _ ≤ (K^3*r^9+K*r^9)*N^3 := by gcongr; norm_num
    _ = _ := by ring

end Multiplicity

end BeyondBox.Pairs
