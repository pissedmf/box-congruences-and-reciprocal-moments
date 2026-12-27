module

public import BeyondBox.SquareSieve.Count
public import BeyondBox.SquareSieve.Bad

/-!
# Sieve lower bound for each prescribed square
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open SquareTail

/-- Apply the fixed-class sieve to every q in the family. -/
theorem retained_mass {S : Samples} {w : Weight} {κ c l H δ : ℝ} {P q : ℕ}
    (a : ℕ) (hP : 200 ≤ P) (hc : 0 < c) (hH : 1 < H) (hδ : 0 < δ)
    (hl : δ < l / 3) (hd : δ < (3 / 8) / 2)
    (hM : (P.factorial : ℝ) ≤ H ^ δ) (hsep : Separated H κ)
    (hU : Uniform S w κ l c H) (hw : ∀ x ∈ S H q, 0 ≤ w H x)
    (hq : Qrange H κ q) :
    mass c H q P.factorial / 4 ≤ ∑ x ∈ retained S P a H δ q, w H x := by
  have hp : 0 < H := by linarith
  have hsmall : H ^ δ < H ^ (3 / 8 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hH (by linarith)
  have hpos := Nat.factorial_pos P
  have hmc := hq.coprime hsep hpos (hM.trans_lt hsmall)
  have hmu : (P.factorial : ℝ) ≤ H ^ l :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le hH.le (by linarith))
  have base := (hU q hq P.factorial hpos hmu hmc (residue _ (seed P a))).1
  have he : retained S P a H δ q = (S H q).filter (fun x =>
      residue P.factorial x = residue P.factorial (seed P a) ∧
        ∀ p ∈ small P H δ, ¬ extra p q x) := by
    ext x
    constructor <;> intro hx <;> exact mem_filter.mpr (mem_filter.mp hx)
  rw [he]
  refine sift (residue P.factorial (seed P a)) hw (small P H δ)
    (fun p => extra p q) ?_ ?_ (by unfold mass; positivity) base ?_
  · intro p h
    obtain ⟨_, hprime, hgt⟩ := (mem_small hp).mp h
    exact ⟨hP.trans_lt hgt, base_coprime hprime hgt⟩
  · intro p h
    obtain ⟨hu, hprime, hgt⟩ := (mem_small hp).mp h
    exact extra_card _ hprime (by omega)
      (hprime.coprime_iff_not_dvd.mp (hq.coprime hsep hprime.pos (hu.trans_lt hsmall)))
  · intro p h z
    obtain ⟨hu, hprime, _⟩ := (mem_small hp).mp h
    have hpc := hq.coprime hsep hprime.pos (hu.trans_lt hsmall)
    rw [← mass_product]
    exact (hU q hq _ (Nat.mul_pos hpos (pow_pos hprime.pos 2))
      (size_modulus hH hl hM hu) (hmc.mul_left (hpc.pow_left 2)) z).2

theorem retained_count {S : Samples} {w : Weight} {κ c l H δ : ℝ} {P q : ℕ}
    (a : ℕ) (hP : 200 ≤ P) (hc : 0 < c) (hH : 1 < H) (hδ : 0 < δ)
    (hl : δ < l / 3) (hd : δ < (3 / 8) / 2)
    (hM : (P.factorial : ℝ) ≤ H ^ δ) (hsep : Separated H κ)
    (hU : Uniform S w κ l c H) (hw : ∀ x ∈ S H q, 0 ≤ w H x ∧ w H x ≤ 1)
    (hq : Qrange H κ q) :
    mass c H q P.factorial / 4 ≤ ((retained S P a H δ q).card : ℝ) := by
  refine (retained_mass a hP hc hH hδ hl hd hM hsep hU
    (fun x hx => (hw x hx).1) hq).trans ?_
  calc
    _ ≤ ∑ _ ∈ retained S P a H δ q, (1 : ℝ) :=
      sum_le_sum fun x hx => (hw x (mem_filter.mp hx).1).2
    _ = _ := by simp

end BeyondBox.SquareSieve
