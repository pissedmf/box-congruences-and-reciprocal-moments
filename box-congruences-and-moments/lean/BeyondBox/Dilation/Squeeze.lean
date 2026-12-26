module

public import BeyondBox.Dilation.Long

/-!
# The two rectangle comparisons and the two thin strips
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

variable {F : ℝ → ℝ} {L h s z : ℝ} {T : Finset (ℝ → ℝ)} {w : ℕ}

theorem squeeze (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (hc : 0 < c) (A B : ℝ) (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ u,
      c*exp (A-h+(B-h)) - 4*ε ≤ mass r u c X A B ∧
      mass r u c X A B ≤ c*exp (A+h+(B+h)) + 4*ε := by
  let L := max 0 (max (A+h) (B+h))
  have hA : A+h ≤ L := le_max_of_le_right (le_max_left _ _)
  have hB : B+h ≤ L := le_max_of_le_right (le_max_right _ _)
  have hL : 0 ≤ L := le_max_left _ _
  have ht := (decay (by norm_num : (0:ℝ)<32)).const_mul (c * exp B)
  rw [mul_zero] at ht
  obtain ⟨k,⟨hk,hk'⟩,he,hk''⟩ :=
    (((eventually_ge_atTop (0:ℝ)).and (eventually_ge_atTop (h-A))).and
      ((long m a hδ hl hc L hε).and (ht.eventually (gt_mem_nhds hε)))).exists
  change c * exp B * exp (-(32/16)*k) < ε at hk''
  have hs : c*exp (0+(B-2*k)) < ε := by
    rw [zero_add,sub_eq_add_neg,exp_add,← mul_assoc]
    norm_num at hk''
    exact hk''
  have hs' : c*exp (-2*k+(B-h)) < ε := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith : -2*k+(B-h) ≤ 0+(B-2*k))) hc.le) hs
  have hu := compare m a hδ hl hc (show -2*k ≤ A by linarith) B (2*k) hh hε
  have hv := compare m a hδ hl hc (show -2*k-2*k ≤ A-h-2*k by linarith)
    (B-h+2*k) (-(2*k)) hh hε
  rw [show A-h-2*k+h- -(2*k) = A by ring,show B-h+2*k+h+ -(2*k) = B by ring] at hv
  have h₀ := he 0 (B-2*k) hL (by linarith)
  rw [show 0-2*k = -2*k by ring,sub_add_cancel] at h₀
  filter_upwards [hu,hv,h₀,he (-2*k) (B-h) (by linarith) (by linarith),
    he (A+h) (B+h) hA hB,he (A-h) (B-h) (by linarith) (by linarith)]
    with X hu hv h₀ h₁ h₂ h₃
  intro r hw u
  have e₀ := (abs_le.mp (h₀ r hw u)).2
  have e₁ := (abs_le.mp (h₁ r hw u)).2
  have e₂ := (abs_le.mp (h₂ r hw u)).2
  have e₃ := (abs_le.mp (h₃ r hw u)).1
  constructor
  · linarith only [e₁,e₃,hv r hw u,hs']
  linarith only [e₀,e₂,hu r hw u,hs]

end Dilation

end BeyondBox.Pairs
