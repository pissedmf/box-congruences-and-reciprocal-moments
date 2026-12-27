module

public import BeyondBox.HyperTransfer.Exponent

/-!
# Reduced approximations and the manuscript irrationality exponent
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

variable {α p σ b : ℝ}

/-- Supremum taken over reduced rationals of unbounded denominator. -/
def reducedExponent (α : ℝ) : EReal :=
  sSup {z : EReal | ∃ p : ℝ, z = p ∧
    ∃ᶠ n : ℕ in atTop, ∃ r : ℚ, r.den = n ∧ |α-(r:ℝ)| < (n:ℝ)^(-p)}

theorem reduced_frequent (hi : Irrational α) (hp : 2 < p)
    (hf : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, α ≠ m/n ∧ |α-m/n| < (n:ℝ)^(-p)) :
    ∃ᶠ n : ℕ in atTop, ∃ r : ℚ, r.den = n ∧ |α-(r:ℝ)| < (n:ℝ)^(-p) := by
  rw [frequently_atTop]
  intro D
  have he := tendsto_natCast_atTop_atTop.eventually (Limit.escape hi D)
  obtain ⟨n,⟨m,_,hm⟩,hn,hh⟩ :=
    (hf.and_eventually ((eventually_gt_atTop (0:ℕ)).and he)).exists
  let r := (m:ℚ) / n
  have hd : r.den ∣ n := by
    have ht := Rat.den_dvd m (n:ℤ)
    rw [Rat.divInt_eq_div,Int.cast_natCast] at ht
    exact Int.natCast_dvd_natCast.mp ht
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp' := zero_lt_one.trans_le hn'
  have hd' : (r.den : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn hd
  have hr : |α-(r:ℝ)| < (n:ℝ)^(-p) := by simpa [r] using hm
  have hl : |α-(r:ℝ)| ≤ 1/(n:ℝ)^2 := by
    refine hr.le.trans ((rpow_le_rpow_of_exponent_le hn' (by linarith : -p ≤ -(2:ℝ))).trans_eq ?_)
    rw [rpow_neg hp'.le,rpow_two,one_div]
  have ht : |α*r.den-r.num| ≤ 1/(n:ℝ) := by
    have hv : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
    rw [show α*r.den-r.num = (α-(r:ℝ))*r.den by rw [Rat.cast_def]; field_simp,
      abs_mul,abs_of_pos hv]
    exact (mul_le_mul hl hd' hv.le (by positivity)).trans_eq (by field_simp)
  refine ⟨r.den,hh r ht,r,rfl,hr.trans_le ?_⟩
  exact rpow_le_rpow_of_nonpos (by exact_mod_cast r.den_pos) hd' (by linarith)

theorem typeTwo_of_reduced (hi : Irrational α) (he : reducedExponent α = (2:ℝ)) :
    TypeTwo α := by
  refine ⟨hi,fun δ hδ h => ?_⟩
  have hp : 2 < 2+δ/2 := by linarith
  have hf := reduced_frequent hi hp
    (h.frequently_lt_rpow_neg (by linarith : 2+δ/2 < 2+δ))
  have ht : ((2+δ/2 : ℝ) : EReal) ≤ reducedExponent α :=
    le_sSup (s:={z : EReal | ∃ p : ℝ, z = p ∧
      ∃ᶠ n : ℕ in atTop, ∃ r : ℚ, r.den = n ∧ |α-(r:ℝ)| < (n:ℝ)^(-p)})
      ⟨_,rfl,hf⟩
  rw [he,EReal.coe_le_coe_iff] at ht
  exact hp.not_ge ht

end BeyondBox.HyperTransfer
