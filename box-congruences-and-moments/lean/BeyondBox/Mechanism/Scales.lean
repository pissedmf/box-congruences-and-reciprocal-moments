module

public import BeyondBox.Mechanism.Fractions

/-!
# Dyadic covers for infinitely many exact quadruple clusters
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

def Witness (x B c : ℝ) (N : ℕ) := ∃ q : ℕ, 0 < q ∧ c*N ≤ total N q ∧
  ∃ z : ℤ, |x-z/q| ≤ B/(N:ℝ)^3

def frequent (B c : ℝ) := {x ∈ Set.Icc (0:ℝ) 1 | ∃ᶠ N in atTop, Witness x B c N}

def allowance (A ε : ℝ) (j : ℕ) := A*((2:ℝ)^(j+1))^(3+ε)

def centers (A ε : ℝ) (j : ℕ) := labels ((2^(j+1))^2) (allowance A ε j)

def radius (B : ℝ) (j : ℕ) := B / ((2:ℝ)^j)^3

def around (B : ℝ) (j : ℕ) (a : Label) :=
  Set.Icc (center a - radius B j) (center a + radius B j)

def Restriction (c A ε : ℝ) := ∀ N q : ℕ, 0 < N → 0 < q → c*N ≤ total N q →
  ∃ g m : ℕ, 0 < g ∧ 0 < m ∧ q = g^2*m ∧ cost g m ≤ A*(N:ℝ)^(3+ε)

theorem radius_zero (B : ℝ) : Tendsto (radius B) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))

theorem frequent_capture (hc : 0 < c) (hb : 0 < B) (ha : 0 < A) (he : 0 < ε)
    (hr : Restriction c A ε) (hx : x ∈ frequent B c) :
    ∃ᶠ j : ℕ in atTop, ∃ a ∈ centers A ε j, x ∈ around B j a := by
  refine frequently_atTop.mpr fun k => ?_
  have ht : Tendsto (fun N : ℕ => B/(N:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN,⟨q,hq,hh,z,hz⟩,hu⟩ :=
    frequently_atTop.mp (hx.2.and_eventually (ht.eventually (ge_mem_nhds zero_lt_one))) (2^k)
  have hn := (show 0 < (2:ℕ)^k by positivity).trans_le hN
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hn (by decide : (1:ℕ)<2)
  have hk := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp (hN.trans_lt hj')
  obtain ⟨g,m,hg,hm,hq',hl⟩ := hr N q hn hq hh
  have he' : cost g m ≤ allowance A ε j := by
    have h : (N:ℝ) ≤ 2^(j+1) := by exact_mod_cast hj'.le
    refine hl.trans ?_
    unfold allowance
    gcongr
  obtain ⟨a,ha',hx'⟩ := label_for hj'.le hq (lt_of_lt_of_le (by positivity) hh) hg hm hq'
    he' (enclosed hx.1 hz hu hq)
  refine ⟨j,Nat.le_of_lt_succ hk,a,ha',?_⟩
  have hw : |x-z/q| ≤ radius B j := hz.trans (div_le_div_of_nonneg_left hb.le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj : (2:ℝ)^j ≤ N) _))
  rw [abs_le] at hw
  rw [around,hx',Set.mem_Icc]
  constructor <;> linarith

end Multiplicity

end BeyondBox.Pairs
