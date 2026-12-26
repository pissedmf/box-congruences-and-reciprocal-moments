module

public import BeyondBox.Specialization.Budget

/-!
# A prime of controlled size with a root outside an exceptional set

The coefficient exponent b and the degree bound D must be fixed.
The exceptional set itself can be arbitrary, with cardinality at
most M to a power strictly smaller than a.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Specialization

variable {M a b c D : ℕ} {f : ℤ[X]} {T : Finset ℕ}

theorem good_prime (hm : 4 ≤ M) (hm' : 16 * D^2 ≤ M)
    (ha : c < a) (ht : T.card ≤ M^c)
    (hf : f.Monic) (hd : 0 < f.natDegree) (hd' : f.natDegree ≤ D)
    (hh : ∀ j < f.natDegree, (f.coeff j).natAbs ≤ M^b) :
    ∃ p : ℕ, p.Prime ∧ M^a < p ∧ p ≤ M^upperExp D a b ∧ p ∉ T ∧
      ∃ z : ℤ, (p : ℤ) ∣ f.eval z := by
  let L := M^lengthExp D a b
  have h1 : 1 ≤ M := by omega
  have hL : 4 ≤ L := hm.trans (Nat.le_self_pow (by unfold lengthExp; omega) M)
  have hs : 16 * D^2 * M^a ≤ L := scale_up hm' h1 (by unfold lengthExp; omega)
  have ht' : 16 * D^2 * T.card ≤ M^a :=
    (Nat.mul_le_mul_left _ ht).trans (scale_up hm' h1 ha)
  have hH : D * M^b ≤ L :=
    scale_up (by nlinarith : D ≤ M) h1 (by unfold lengthExp; omega)
  have hy : 0 < M^a := by positivity
  have hb := cost_small hd' (ht.trans (pow_le_pow_right₀ h1 ha.le)) hy
    (show 1 < L by omega) hs ht' (log_separation D a b M)
  obtain ⟨p,hp,hlo,hhi,he,i,_,hi⟩ :=
    criterion hf (2*L) T hy (by positivity) (by omega : 0 < L)
      (controlled hf hd hd' hh hH hL) hb
  rw [upperExp,pow_mul]
  refine ⟨p,hp,hlo,hhi,he, (2*L + i : ℤ), ?_⟩
  exact Int.natCast_dvd.mpr hi

end BeyondBox.Specialization
