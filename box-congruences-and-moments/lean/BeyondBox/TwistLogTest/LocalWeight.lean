module

public import BeyondBox.TwistLogTest.Residues

/-!
# Local densities and weights in the combined split-cubic test
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest


/-- Primitive density for the congruence p^e ∣ Q. -/
def tailDensity (p e : ℕ) : ℝ :=
  ((splitResidues p e).card:ℝ) / ((p:ℝ)^e)^2

theorem tailDensity_eq {p e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (he : 0 < e) :
    tailDensity p e = 4*(1-1/(p:ℝ))/(p:ℝ)^e := by
  rw [tailDensity,split_residue_count hp hp2 he,Nat.totient_prime_pow hp he]
  push_cast [Nat.cast_sub hp.one_le]
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ht : (p:ℝ)^e = (p:ℝ)^(e-1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  rw [ht]
  field_simp

theorem primitive_good_two : ¬(2 ∣ (1:ℕ) ∧ 2 ∣ (2:ℕ)) ∧ ¬4 ∣ absSplit 1 2 := by
  decide

/-- The second term is the density of pairs divisible by p in both entries. -/
theorem bad_density_le {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    tailDensity p 2 + 1/(p:ℝ)^2 ≤ 5/(p:ℝ)^2 := by
  rw [tailDensity_eq hp hp2 (by decide),← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [show 0 ≤ 1/(p:ℝ) by positivity]

/-- The density of exact valuation two on primitive pairs. -/
def delta (p : ℕ) := tailDensity p 2 - tailDensity p 3

theorem delta_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    delta p = 4*(1-1/(p:ℝ))^2/(p:ℝ)^2 := by
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [delta,tailDensity_eq hp hp2 (by decide),tailDensity_eq hp hp2 (by decide)]
  field_simp

def splitWeight (p : ℕ) : ℝ := p * delta p

theorem splitWeight_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    splitWeight p = 4*(1-1/(p:ℝ))^2/(p:ℝ) := by
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [splitWeight,delta_eq hp hp2]
  field_simp

theorem splitWeight_bounds {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    4/(p:ℝ)-8/(p:ℝ)^2 ≤ splitWeight p ∧ splitWeight p ≤ 4/(p:ℝ) := by
  have hpp : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp2)
  have hp0 : (0:ℝ) < p := by linarith
  rw [splitWeight_eq hp hp2]
  constructor <;> field_simp <;> nlinarith

end BeyondBox.TwistLogTest
